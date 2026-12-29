import CriticalFK.P1052Data
import CriticalFK.P612RootChart
import MoT.S13S1A

/-! P1052: the chart `incl` of the disk around the mark is jointly measurable, also at the root 1. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1052
open S49 ST3 P467 P610 S44
open P615 (Dat dat tot incl rootBack)

local instance : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
local instance : BorelSpace Sph := ⟨rfl⟩
local instance : TopologicalSpace.MetrizableSpace Sph := TopologicalSpace.metrizableSpace_of_t3_secondCountable Sph

/-- Continuous on the closed half-plane, with values in it. -/
def Closed (F : SphereMap) : Prop := ContinuousOn F (closure half) ∧ MapsTo F (closure half) (closure half)

theorem closed_piece {v w : Node} (hv : Closed v.chart) {s t : Side} {c : Curve} {k : ℕ} (hw : v.piece s t c k = some w) : Closed w.chart := by
  obtain ⟨p, hp, hc, -, -⟩ := P468.piece_entry hw
  have hC : Closed p.F := ⟨(hp.2 .left).1.1.2, fun z hz => closure_mono (S13S1.sub_half hp) (S13S1.Push.chart_closure (hp.2 .left).1 hz)⟩
  rw [hc]
  exact ⟨hv.1.comp hC.1 hC.2, hv.2.comp hC.2⟩

theorem closed_bead (s : Side) (x : Duo) (σ : List ℕ) {v : Node} (hv : bead s x σ = some v) : Closed v.chart := by
  induction σ generalizing v with
  | nil =>
    obtain rfl : (⟨0, x, id⟩ : Node) = v := Option.some.inj hv
    exact ⟨continuousOn_id, mapsTo_id _⟩
  | cons k σ ih =>
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    exact closed_piece (ih hu) huv

theorem closed_cell {s : Side} {x : Duo} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) : Closed v.chart := by
  obtain ⟨-, u, k, hu, huv⟩ := P468.cell_entry hv
  exact closed_piece (closed_bead s x σ hu) huv

/-- Interior points which tend to 0. -/
def near (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem near_mem (n : ℕ) : near n ∈ H := by
  change 0 < (near n).im
  simp only [near, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
  positivity

theorem near_tendsto : Tendsto near atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have H := h.mul_const Complex.I
  rw [Complex.ofReal_zero, zero_mul] at H
  exact H

theorem chart_near {s : Side} {x : Duo} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v) :
    Tendsto (fun n => pt (localCoord v.chart (near n))) atTop (𝓝 (v.chart (pt 0))) := by
  have hm := (P468.cell_charted hv).maps
  have hn : ∀ n, pt (near n) ∈ half := fun n => ⟨near n, near_mem n, rfl⟩
  have ht : Tendsto (fun n => pt (near n)) atTop (𝓝 (pt 0)) := (OnePoint.continuous_coe.tendsto 0).comp near_tendsto
  have h0 : pt 0 ∈ closure half := mem_closure_of_tendsto ht (Eventually.of_forall hn)
  have H := ((closed_cell hv).1 _ h0).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n => subset_closure (hn n)⟩)
  refine H.congr fun n => ?_
  obtain ⟨w, -, hw⟩ := hm (hn n)
  change v.chart (pt (near n)) = pt (value (v.chart (pt (near n))))
  rw [← hw]
  rfl

/-- The chart at the root 0 of the disk. -/
def tip (s : Side) (σ : List ℕ) (x : Duo) : Sph := (cell s x σ).elim (pt 0) fun v => v.chart (pt 0)

theorem tip_measurable (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) : AEMeasurable (tip s σ) duoLaw := by
  have m : MeasurableSet {x | mc s σ x = none} := measurableSet_eq_fun (measurable_mc s σ) measurable_const
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun n x => if mc s σ x = none then pt 0 else pt (cellMap s σ (x, near n))) (fun n => ?_) ?_
  · exact (Measurable.ite m measurable_const (OnePoint.continuous_coe.measurable.comp
      ((measurable_cellMap s σ).comp (measurable_id.prodMk measurable_const)))).aemeasurable
  · filter_upwards [tree_ok c1 c2] with x ht
    have hc := cell_mc ht s hσ
    unfold tip
    cases hv : cell s x σ with
    | none =>
      rw [hv] at hc
      simp only [← hc, Option.map_none, ite_true, Option.elim_none]
      exact tendsto_const_nhds
    | some v =>
      rw [hv] at hc
      simp only [← hc, Option.map_some, reduceCtorEq, ite_false, Option.elim_some]
      refine (chart_near hv).congr fun n => ?_
      rw [cellMap_eq ht hv (near_mem n)]

theorem measurable_rootBack : Measurable fun q : ℂ × ℂ => rootBack q.1 q.2 := by
  have ms : Measurable fun q : ℂ × ℂ => star q.1 := continuous_star.measurable.comp measurable_fst
  exact (ms.mul (measurable_fst.sub measurable_snd)).div (measurable_fst.mul (ms.sub measurable_snd))

theorem measurable_rootH : Measurable fun q : ℂ × ℂ => rootH q.1 q.2 := by
  have ms : Measurable fun q : ℂ × ℂ => star q.1 := continuous_star.measurable.comp measurable_fst
  exact ((measurable_fst.mul ms).mul (measurable_const.sub measurable_snd)).div (ms.sub (measurable_fst.mul measurable_snd))

theorem content_mem {s : Side} {σ : List ℕ} {p : MDuo} (hp : p ∈ At s σ) : (content s σ p).2 ∈ H := by
  obtain ⟨v, hv, hu⟩ := hp
  have e := content_fiber hv p.2
  rw [show (p.1, p.2) = p from rfl] at e
  rw [e]
  exact Function.invFunOn_mem hu

/-- **The map `k`.** -/
theorem incl_measurable (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ []) :
    ∃ k : MDuo × ℂ → ℂ, Measurable k ∧ ∀ᵐ p ∂markedLaw.restrict (At s σ), ∀ u, ‖u‖ < 1 ∨ u = 1 → k (p, u) = incl s σ p u := by
  have hf := free_measurable c1 c2 s hσ
  have ht := marked_fst_aemeasurable (tip_measurable c1 c2 s hσ)
  let f := hf.2.1.mk _
  let g := ht.mk _
  let k : MDuo × ℂ → ℂ := fun q => if ‖q.2‖ < 1 then rootBack q.1.2 (cellMap s σ (q.1.1, rootH (f q.1).2 q.2))
    else rootBack q.1.2 (value (g q.1))
  have mk : Measurable k := by
    refine Measurable.ite (measurableSet_lt measurable_snd.norm measurable_const) ?_ ?_
    · exact measurable_rootBack.comp (measurable_fst.snd.prodMk ((measurable_cellMap s σ).comp (measurable_fst.fst.prodMk
        (measurable_rootH.comp (((hf.2.1.measurable_mk).comp measurable_fst).snd.prodMk measurable_snd)))))
    · exact measurable_rootBack.comp (measurable_fst.snd.prodMk
        (Lib.N34_4.OfChordMeas.measurable_value.comp (ht.measurable_mk.comp measurable_fst)))
  refine ⟨k, mk, ?_⟩
  filter_upwards [hf.2.1.ae_eq_mk, ae_restrict_of_ae ht.ae_eq_mk, ae_restrict_of_ae (marked_fst_ae (tree_ok c1 c2)),
    ae_restrict_mem₀ hf.1] with p h1 h2 h3 hp
  have hw := content_mem hp
  obtain ⟨v, hv, -⟩ := hp
  intro u hu
  by_cases h : ‖u‖ < 1
  · simp only [k, h, ite_true, incl, hv, Option.elim_some]
    rw [show f p = content s σ p from h1.symm, cellMap_eq h3 hv (P612.rootH_mem hw h)]
  · obtain rfl := hu.resolve_left h
    simp only [k, h, ite_false, incl, hv, Option.elim_some]
    rw [show g p = tip s σ p.1 from h2.symm, show rootH (content s σ p).2 1 = 0 by simp [rootH]]
    simp only [tip, hv, Option.elim_some]
    rfl

end CriticalFK.P1052
#print axioms CriticalFK.P1052.incl_measurable
