import CriticalFK.P1682Gaps
import CriticalFK.P1291Paths

/-! P1735: null sets pass from the pair of fans to the limit of an extraction, for paths and sources at addresses of BOTH sides. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1735
open S48 I01 S03 P659 P1160 P1645 P1682

/-- The limit values at addresses of both sides. -/
def two (L : PrimaryLimit) {N : ℕ} (as : Fin N → Bool × List ℕ) : P1679.Vals N :=
  fun i => (pathAt L (sideAddress (as i).1 (as i).2), L.sources (Encodable.encode (sideAddress (as i).1 (as i).2)))

theorem obs2_measurable {N : ℕ} (as : Fin N → Bool × List ℕ) (P : ℝ) : Measurable (obs2 as P) :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (0 : Fin 1)).comp
    ((P1679.num_measurable P).comp (P1679.obs_measurable (as i).1 fun _ : Fin 1 => (as i).2))

theorem obs2_tendsto {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} (hP : Tendsto p.scale atTop atTop) (h : P964.Conv p ω)
    {N : ℕ} (as : Fin N → Bool × List ℕ) : Tendsto (fun j => obs2 as (p.scale j) (p.finite j ω)) atTop (𝓝 (two (p.limit ω) as)) :=
  tendsto_pi_nhds.2 fun i => (tendsto_pi_nhds.1 (P1679.num_tendsto hP h (as i).1 fun _ : Fin 1 => (as i).2)) 0

theorem hole_measurable (M P : ℝ) (b : Bool × List ℕ) : MeasurableSet {x | Hole M P b x} := by
  have h0 : Measurable fun x => obs2 (fun _ : Fin 1 => b) P x 0 := measurable_pi_iff.1 (obs2_measurable _ P) 0
  have h : Measurable fun x => P1153.tot (obs2 (fun _ : Fin 1 => b) P x 0).1 0 := (P1311.tot_measurable 0).comp h0.fst
  exact (measurableSet_le measurable_const h).inter (measurableSet_le h measurable_const)

theorem tot_continuous : Continuous fun w : S12.SidePath => P1153.tot w 0 := (P1291.continuous_start 0).add (P1291.continuous_start 1)

/-- The bound of `TwoSides` along a sequence of samples. -/
def Bound {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ (N : ℕ) (as : Fin N → Bool × List ℕ) (b : Bool × List ℕ), (∀ i, ¬ (b.1 = (as i).1 ∧ b.2 <+: (as i).2)) → ∀ M : ℝ, 1 < M →
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ j in atTop, ∀ V : Set (P1679.Vals N), MeasurableSet V →
      p.law.map (p.finite j) {x | Hole M (p.scale j) b x ∧ obs2 as (p.scale j) x ∈ V} ≤ K * pairLaw (p.scale j) {x | obs2 as (p.scale j) x ∈ V}

theorem bound_of (h2 : TwoSides) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (hp : P965.Extraction p) : Bound p := by
  intro N as b hb M hM
  rcases hp with hp | ⟨n, hp⟩
  · refine ⟨1, ENNReal.one_ne_top, .of_forall fun j V _ => ?_⟩
    rw [(hp.2.1 j).2.2, one_mul]
    exact measure_mono fun x hx => hx.2
  · obtain ⟨hn, hscale, hf, -⟩ := hp
    obtain ⟨K, hK, h⟩ := h2 N as b hb M hM
    refine ⟨K, hK, (hn.eventually h).mono fun j hj V hV => ?_⟩
    rw [(hf j).2, hscale]
    exact hj V hV

/-- A child of the first root which is not read, nor anything below it. -/
theorem hole_exists {N : ℕ} (as : Fin N → Bool × List ℕ) : ∃ i : ℕ, ∀ k, ¬ (false = (as k).1 ∧ [i] <+: (as k).2) := by
  refine ⟨(Finset.univ.sup fun k => (as k).2.headD 0) + 1, fun k h => ?_⟩
  obtain ⟨t, ht⟩ := h.2
  have h1 : (as k).2.headD 0 ≤ Finset.univ.sup fun k => (as k).2.headD 0 := Finset.le_sup (f := fun k => (as k).2.headD 0) (Finset.mem_univ k)
  have h2 : (as k).2.headD 0 = (Finset.univ.sup fun k => (as k).2.headD 0) + 1 := by rw [← ht]; rfl
  omega

/-- **Null sets pass from the pair of fans to the limit of an extraction**, both sides. -/
theorem two_ac {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {p : PrimaryData Ω} {y : PrimaryData Y} (X : P964.Ext p) (hB : Bound p)
    {t : ℕ → ℕ} (ht : StrictMono t) (ys : y.scale = p.scale ∘ t) (yp : IsProbabilityMeasure y.law)
    (yf : ∀ j, Measurable (y.finite j) ∧ y.law.map (y.finite j) = pairLaw (y.scale j)) (yc : ∀ᵐ ω ∂y.law, P964.Conv y ω)
    {N : ℕ} (as : Fin N → Bool × List ℕ) :
    AEMeasurable (fun ω => two (p.limit ω) as) p.law ∧ AEMeasurable (fun ω => two (y.limit ω) as) y.law ∧
    p.law.map (fun ω => two (p.limit ω) as) ≪ y.law.map (fun ω => two (y.limit ω) as) := by
  have pp := X.prob
  have hyP : Tendsto y.scale atTop atTop := by rw [ys]; exact X.scale.comp ht.tendsto_atTop
  obtain ⟨i, hi⟩ := hole_exists as
  have mr : Measurable fun ω => (p.limit ω).perimeter (sideAddress false [i]) :=
    by
      simp only [P1679.perimeter_path]
      exact tot_continuous.measurable.comp (val_measurable X.tree (sideAddress false [i])).snd.snd.snd
  have c1 : ∀ᵐ ω ∂p.law, Tendsto (fun j => obs2 as (p.scale (t j)) (p.finite (t j) ω)) atTop (𝓝 (two (p.limit ω) as)) :=
    X.conv.mono fun ω h => (obs2_tendsto X.scale h as).comp ht.tendsto_atTop
  have c2 : ∀ᵐ ω ∂y.law, Tendsto (fun j => obs2 as (y.scale j) (y.finite j ω)) atTop (𝓝 (two (y.limit ω) as)) :=
    yc.mono fun ω h => obs2_tendsto hyP h as
  have mf : ∀ j, Measurable fun ω => obs2 as (p.scale (t j)) (p.finite (t j) ω) := fun j => (obs2_measurable as _).comp (X.finite _)
  have mg : ∀ j, Measurable fun ω => obs2 as (y.scale j) (y.finite j ω) := fun j => (obs2_measurable as _).comp (yf j).1
  have mu := aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mf j).aemeasurable) c1
  have mv := aemeasurable_of_tendsto_metrizable_ae atTop (fun j => (mg j).aemeasurable) c2
  refine ⟨mu, mv, Measure.AbsolutelyContinuous.mk fun S hS h0 => ?_⟩
  rw [Measure.map_apply_of_aemeasurable mv hS] at h0
  have key : ∀ m : ℕ, ∀ᵐ ω ∂p.law, ω ∈ {ω | ((m : ℝ) + 2)⁻¹ < (p.limit ω).perimeter (sideAddress false [i]) ∧
      (p.limit ω).perimeter (sideAddress false [i]) < (m : ℝ) + 2} → two (p.limit ω) as ∈ Sᶜ := by
    intro m
    have hm : (1 : ℝ) < (m : ℝ) + 2 := by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    obtain ⟨K, hK, hbound⟩ := hB N as (false, [i]) hi _ hm
    refine limit_null (μ := p.law) (ν := y.law) (K := K) (f := fun j ω => obs2 as (p.scale (t j)) (p.finite (t j) ω))
      (g := fun j ω => obs2 as (y.scale j) (y.finite j ω))
      (u := fun ω => two (p.limit ω) as) (v := fun ω => two (y.limit ω) as)
      (Wj := fun j => {ω | Hole ((m : ℝ) + 2) (p.scale (t j)) (false, [i]) (p.finite (t j) ω)})
      mf mg mu mv (fun j => (X.finite _) (hole_measurable _ _ _))
      hK c1 c2 ?_ ((measurableSet_lt measurable_const mr).inter (measurableSet_lt mr measurable_const)) ?_ hS.compl.nullMeasurableSet
      (measure_eq_zero_iff_ae_notMem.1 h0)
    · filter_upwards [X.conv] with ω q q4
      have q5 := (((tot_continuous.tendsto _).comp
        (tendsto_pi_nhds.1 (obs2_tendsto X.scale q fun _ : Fin 1 => (false, [i])) 0).fst_nhds)).comp ht.tendsto_atTop
      have q6 : P1153.tot (two (p.limit ω) (fun _ : Fin 1 => (false, [i])) 0).1 0 = (p.limit ω).perimeter (sideAddress false [i]) :=
        (P1679.perimeter_path _ _).symm
      rw [q6] at q5
      filter_upwards [q5.eventually (lt_mem_nhds q4.1), q5.eventually (gt_mem_nhds q4.2)] with j r1 r2
      exact ⟨r1.le, r2.le⟩
    · filter_upwards [ht.tendsto_atTop.eventually hbound] with j hj V hV
      have hj' := hj V hV
      have m1 : MeasurableSet {x | obs2 as (p.scale (t j)) x ∈ V} := obs2_measurable as _ hV
      have m2 := (hole_measurable ((m : ℝ) + 2) (p.scale (t j)) (false, [i])).inter m1
      have es : y.scale j = p.scale (t j) := by rw [ys]; rfl
      have l2 := (yf j).2
      rw [es] at l2
      rw [← l2, Measure.map_apply (yf j).1 m1] at hj'
      have hj2 := (Measure.map_apply (μ := p.law) (X.finite (t j)) m2).symm.trans_le hj'
      rw [es]
      exact hj2
  rw [Measure.map_apply_of_aemeasurable mu hS]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_all_iff.2 key, X.conv] with ω h hc
  have h4 : 0 < (p.limit ω).perimeter (sideAddress false [i]) := by
    rw [P1679.perimeter_path]
    exact (hc.good (sideAddress false [i])).start
  set r := (p.limit ω).perimeter (sideAddress false [i])
  obtain ⟨m, hm⟩ := exists_nat_gt (max r r⁻¹)
  refine h m ⟨?_, ?_⟩
  · refine inv_lt_of_inv_lt₀ h4 ?_
    linarith [le_max_right r r⁻¹]
  · linarith [le_max_left r r⁻¹]

end CriticalFK.P1735
