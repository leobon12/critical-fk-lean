import CriticalFK.P463Stage
import CriticalFK.S44StatementsTexts
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsMap

/-! P463: the readout of the critical branch is almost measurable. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05

variable {X : Type} [MeasurableSpace X]

theorem pinch_meas {c : X → PinchDisk S05.D} (h1 : Measurable fun x => (c x).disk) (h2 : Measurable fun x => (c x).time)
    (h3 : Measurable fun x => (c x).side) (h4 : Measurable fun x => (c x).positive) (h5 : Measurable fun x => (c x).perimeter)
    (h6 : Measurable fun x => (c x).root) (h7 : ∀ z, Measurable fun x => (c x).chart z) (h8 : ∀ q, Measurable fun x => (c x).prime q)
    (h9 : Measurable fun x => (c x).boundary) : Measurable c :=
  measurable_comap_iff.2 (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk (h5.prodMk (h6.prodMk
    ((measurable_pi_iff.2 h7).prodMk ((measurable_pi_iff.2 h8).prodMk h9))))))))

theorem geometry_meas {g : X → Geometry} (h1 : ∀ t, Measurable fun x => (g x).full t) (h2 : ∀ t, Measurable fun x => (g x).trunk t)
    (h3 : ∀ t, Measurable fun x => (g x).driver t) (h4 : ∀ t, Measurable fun x => (g x).force t) (h5 : ∀ t, Measurable fun x => (g x).clock t)
    (h6 : ∀ t, Measurable fun x => (g x).complete t) (h7 : ∀ n, Measurable fun x => (g x).excursion n)
    (f1 : Measurable fun x => decide (Continuous (g x).full)) (f2 : Measurable fun x => decide (Continuous (g x).trunk))
    (f3 : Measurable fun x => decide (Continuous (g x).driver)) (f4 : Measurable fun x => decide (Continuous (g x).force)) : Measurable g :=
  measurable_comap_iff.2 ((measurable_pi_iff.2 h1).prodMk ((measurable_pi_iff.2 h2).prodMk ((measurable_pi_iff.2 h3).prodMk
    ((measurable_pi_iff.2 h4).prodMk ((measurable_pi_iff.2 h5).prodMk ((measurable_pi_iff.2 h6).prodMk ((measurable_pi_iff.2 h7).prodMk
      (f1.prodMk (f2.prodMk (f3.prodMk f4))))))))))

theorem decide_meas {P : X → Prop} (h : MeasurableSet {x | P x}) : Measurable fun x => decide (P x) :=
  measurable_to_bool (by convert h using 1; ext x; simp)

/-! ### The charts outside of the closed disk -/

def clP (c : PinchDisk S05.D) : PinchDisk S05.D := { c with chart := cl c.chart }
/-- The exploration with all its charts set to 0 outside of the closed disk; nothing else is changed. -/
def clE (e : S05.E) : S05.E :=
  { e with remaining := fun t => (e.remaining t).map clC, offspring := fun n => (e.offspring n).map clP }
/-- The same for the branch; the chart of the parent is the identity. -/
def clB (b : S07.CriticalBranch) : S07.CriticalBranch := ⟨b.parent, clE b.exploration⟩

/-- The selected charts vanish outside of the closed disk: true for the repaired text of `S05.radialExtension`. -/
def Outside : Prop := ∀ (U : Set ℂ) (z : ℂ), 1 < ‖z‖ → componentChart U z = 0

theorem cl_chart (h0 : Outside) (U : Set ℂ) : cl (componentChart U) = componentChart U := by
  funext z
  unfold cl
  split_ifs with h
  · rfl
  · exact (h0 U z (not_le.1 h)).symm

theorem clE_run (h0 : Outside) (γ : ℝ) (d : MarkedD) (g : Geometry) : clE (pinchRun γ d g) = pinchRun γ d g := by
  have h1 : (fun t => ((pinchRun γ d g).remaining t).map clC) = (pinchRun γ d g).remaining := by
    funext t
    show (if (t : ℝ≥0∞) < duration γ d g then some (stateAt γ d g (completeAt γ d g t)) else none).map clC =
      if (t : ℝ≥0∞) < duration γ d g then some (stateAt γ d g (completeAt γ d g t)) else none
    split_ifs with h
    · have e : clC (stateAt γ d g (completeAt γ d g t)) = stateAt γ d g (completeAt γ d g t) := by
        unfold clC
        rw [show (stateAt γ d g (completeAt γ d g t)).chart = componentChart (targetComponent d g (completeAt γ d g t)) from rfl, cl_chart h0]
        rfl
      exact congrArg some e
    · rfl
  have h2 : (fun n => ((pinchRun γ d g).offspring n).map clP) = (pinchRun γ d g).offspring := by
    funext n
    show ((rawCut γ d g n).map (pinchChild γ d g)).map clP = (rawCut γ d g n).map (pinchChild γ d g)
    rcases hc : rawCut γ d g n with _ | c
    · rfl
    · have k : c.chart = componentChart (bornRegion d g (rationalPoint n)) := by
        unfold rawCut at hc
        simp only at hc
        split_ifs at hc
        all_goals rw [← Option.some.inj hc]
      have e : clP (pinchChild γ d g c) = pinchChild γ d g c := by
        unfold clP
        rw [show (pinchChild γ d g c).chart = c.chart from rfl, k, cl_chart h0, ← k]
        rfl
      exact congrArg some e
  unfold clE
  rw [h1, h2]

namespace Smp
variable {R : Smp X} {γ : ℝ}

theorem at_time (t : ℝ≥0) : Measurable fun x : X => (x, t) := measurable_id.prodMk measurable_const

theorem Full.geom (h : R.Full γ) : Measurable fun x => (pinchRun γ (R.D x) (R.G x)).geometry := by
  have d1 : ∀ t, Measurable fun x => (R.G x).driver t := fun t => (P106.measurable_driver t).comp R.mG
  have d2 : ∀ t, Measurable fun x => (R.G x).force t := fun t => (P106.measurable_force t).comp R.mG
  have d3 : ∀ n, Measurable fun x => (R.G x).excursion n := fun n => (P106.measurable_excursion n).comp R.mG
  refine geometry_meas (fun t => R.T_meas measurable_const) (fun t => (R.tk_meas h.cmp).comp (at_time t)) d1
    d2 (fun t => ((R.Q_meas γ).comp (at_time t)).real_toNNReal) (fun t => h.cmp.comp (at_time t))
    d3 ?_ (decide_meas h.trk) (decide_meas (R.mG P106.measurableSet_driver)) (decide_meas (R.mG P106.measurableSet_force))
  exact decide_meas (by
    have : {x | Continuous (R.T x)} = univ := eq_univ_of_forall R.T_cont
    exact this ▸ MeasurableSet.univ)

theorem Full.len (h : R.Full γ) : Measurable fun x => (pinchRun γ (R.D x) (R.G x)).lengths := by
  by_cases hγ : γ = 2
  · subst γ
    change Measurable fun x => lengthReadout 2 (R.D x) (R.G x)
    simpa only [lengthReadout_two] using h.paths
  have e : (fun x => (pinchRun γ (R.D x) (R.G x)).lengths) = fun x => if h : x ∈ {x | IsCadlag (R.zz γ x)} then (⟨R.zz γ x, h⟩ : LengthPath) else constantLengths 0 := by
    funext x
    exact lengthReadout_ne_two hγ _ _
  rw [e]
  refine Measurable.dite (f := fun x : {x | IsCadlag (R.zz γ x)} => (⟨R.zz γ x.1, x.2⟩ : LengthPath)) (g := fun _ => constantLengths 0) ?_ measurable_const h.cad
  exact Measurable.subtype_mk (measurable_pi_iff.2 fun t => ((R.zz_meas h.cmp h.dur).comp (at_time t)).comp measurable_subtype_coe)

theorem Full.rem (h : R.Full γ) : Measurable fun x => (clE (pinchRun γ (R.D x) (R.G x))).remaining := by
  refine measurable_pi_iff.2 fun t => ?_
  have h1 : Measurable fun x => clC (R.St γ (x, R.cp γ x t)) := (R.St_meas γ).comp (measurable_id.prodMk (h.cmp.comp (at_time t)))
  have e : (fun x => (clE (pinchRun γ (R.D x) (R.G x))).remaining t) =
      fun x => if (t : ℝ≥0∞) < R.du γ x then some (clC (R.St γ (x, R.cp γ x t))) else none := by
    funext x
    show (if (t : ℝ≥0∞) < R.du γ x then some (R.St γ (x, R.cp γ x t)) else none).map clC = _
    split_ifs <;> rfl
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const h.dur) (measurable_some.comp h1) measurable_const

theorem Full.child (h : R.Full γ) (n : ℕ) : Measurable fun x : {x // R.Vd n x} => clP (pinchChild γ (R.D x) (R.G x) (R.cutOf γ n x)) := by
  have v := measurable_subtype_coe (p := fun x => R.Vd n x)
  have mct := (R.ct_meas n).comp v
  have hside : Measurable fun x : {x // R.Vd n x} => birthSide (R.D x) (R.G x) (rationalPoint n) := by
    refine measurable_to_bool ?_
    have k := v (h.side n)
    convert k using 1
    ext x
    exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
  have hpos : Measurable fun x : {x // R.Vd n x} => decide (R.Pos n x) := decide_meas (v (R.Pos_meas n))
  refine pinch_meas ((R.dk_meas γ n).prodMk (h.inc n)) ?_ hside hpos (R.L_meas γ n) ((R.T_meas (R.ct_meas n)).comp v)
    (R.rgnU n).chart_all (fun q => ?_) (bdry_meas.comp (R.dk_meas γ n))
  · exact ((R.Q_meas γ).comp (f := fun x : {x // R.Vd n x} => (x.1, R.ct n x)) (v.prodMk mct)).real_toNNReal
  · refine P91.measurable_label.comp (f := fun x : {x // R.Vd n x} => ((R.dk γ n x).2.2, R.PN γ n x,
      (if (birthSide (R.D x) (R.G x) (rationalPoint n) != decide (R.Pos n x)) then q else -q) / R.L γ n x)) ?_
    refine (measurable_snd.comp (measurable_snd.comp (R.dk_meas γ n))).prodMk ((h.inc n).prodMk (Measurable.div ?_ (R.L_meas γ n)))
    have hb : Measurable fun p : Bool × Bool => if p.1 != p.2 then q else -q := measurable_of_countable _
    exact hb.comp (hside.prodMk hpos)

theorem Full.off (h : R.Full γ) : Measurable fun x => (clE (pinchRun γ (R.D x) (R.G x))).offspring := by
  refine measurable_pi_iff.2 fun n => ?_
  have e : (fun x => (clE (pinchRun γ (R.D x) (R.G x))).offspring n) =
      fun x => if R.Vd n x then some (clP (pinchChild γ (R.D x) (R.G x) (R.cutOf γ n x))) else none := by
    funext x
    show ((rawCut γ (R.D x) (R.G x) n).map _).map clP = _
    rw [raw_eq]
    split_ifs <;> rfl
  rw [e]; exact option_meas (R.Vd_meas n) (h.child n)

theorem Full.run (h : R.Full γ) : Measurable fun x => clE (pinchRun γ (R.D x) (R.G x)) :=
  measurable_comap_iff.2 (h.geom.prodMk (h.len.prodMk (h.dur.prodMk (h.rem.prodMk h.off))))

end Smp

theorem parent_meas : Measurable S07.parentComponent := by
  have hb : Measurable fun d : MarkedD => d.1.1.2.2 := measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))
  refine component_meas measurable_fst (fun z => measurable_const) (measurable_snd.comp measurable_fst) measurable_snd (fun i q => ?_)
    (measurable_subtype_coe.comp hb)
  exact P91.measurable_label.comp (f := fun d : MarkedD => (d.1.1.2.2, d.2, (if i then q else -q) / ((d.1.1.2.2 : Measure ℂ) univ).toReal))
    (hb.prodMk (measurable_snd.prodMk (measurable_const.div (P91.measurable_mass.comp hb).ennreal_toReal)))

/-- A readout which is measurable on full samples is almost measurable under the law of the samples. -/
theorem cut_ae (H : S44.CritMap_exists) {Z : Type} [MeasurableSpace Z] (F : MarkedD → Geometry → Z)
    (h : ∀ (Y : Type) [MeasurableSpace Y] (R : Smp Y), R.Full 2 → Measurable fun y => F (R.D y) (R.G y)) {z : ℝ × ℝ}
    (hz : z ∈ F04.positiveQuadrant) : AEMeasurable (fun p : S07.CutSample => F p.1 p.2) (S44.cutLaw z) := by
  have := J_finite z
  have := S44.critLaw_prob
  have hae : ∀ᵐ p ∂S44.cutLaw z, P112.Marks p.1 ∧ P106.Gen p.2 ∧ Continuous p.2.force ∧ P106.Uq p.2 := by
    have a1 := (Measure.quasiMeasurePreserving_fst (μ := S05.J 2 z) (ν := S44.critLaw)).ae (ae_marks hz)
    have a2 := (Measure.quasiMeasurePreserving_snd (μ := S05.J 2 z) (ν := S44.critLaw)).ae ((S44.critLaw_fine H).and S44.critLaw_steady)
    filter_upwards [a1, a2] with p h1 h2
    refine ⟨h1, h2.1.gen, h2.2.2, fun n m hn hm _ he => ?_⟩
    exact h2.1.uniq n m _ _ _ (P106.exc_iff.2 ⟨hn, rfl, rfl⟩) (P106.exc_iff.2 ⟨hm, rfl, he.symm⟩)
  obtain ⟨S, h0, mS, hS⟩ := hae.exists_measurable_mem
  have hfin : IsFiniteMeasure (S44.cutLaw z) := by unfold S44.cutLaw; infer_instance
  have := finite_sub (μ := S44.cutLaw z) mS
  let R : Smp S := ⟨fun p => p.1.1, fun p => p.1.2, measurable_fst.comp measurable_subtype_coe, measurable_snd.comp measurable_subtype_coe,
    fun p => (hS p p.2).1, fun p => (hS p p.2).2.1⟩
  exact ae_from mS h0 (R.readout_ae 2 F h (fun p => (hS p p.2).2.2.1) (fun p => (hS p p.2).2.2.2) _)

/-- The clock is measurable (third clause; nothing is needed outside the disk). -/
theorem clock_ae (H : S44.CritMap_exists) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    AEMeasurable (fun p => (S07.cutReadout 2 p).exploration.geometry.clock) (S44.cutLaw z) := by
  refine cut_ae H (fun d g => (pinchRun 2 d g).geometry.clock) (fun Y _ R h => ?_) hz
  exact measurable_pi_iff.2 fun t => ((R.Q_meas 2).comp (Smp.at_time t)).real_toNNReal

/-- **The readout of the critical branch, with the charts set to 0 outside of the closed disk, is almost measurable**, with the other two
clauses of `S44.CriticalReadoutMeasurable` unchanged. No assumption on the charts. -/
theorem readout_clipped (H : CriticalFK.S44.CritMap_exists) : ∀ z ∈ F04.positiveQuadrant,
    AEMeasurable (fun p => clB (S07.cutReadout 2 p)) (S44.cutLaw z) ∧ Measurable (@S07.branchPath S05.D) ∧
      AEMeasurable (fun p => (S07.cutReadout 2 p).exploration.geometry.clock) (S44.cutLaw z) := by
  intro z hz
  refine ⟨?_, S07.measurable_branchPath, clock_ae H hz⟩
  have h1 : AEMeasurable (fun p : S07.CutSample => clE (pinchRun 2 p.1 p.2)) (S44.cutLaw z) :=
    cut_ae H (fun d g => clE (pinchRun 2 d g)) (fun Y _ R h => h.run) hz
  have h2 : Measurable fun q : Component S05.D × S05.E => (⟨q.1, q.2⟩ : S07.CriticalBranch) := measurable_comap_iff.2 measurable_id
  exact h2.comp_aemeasurable ((parent_meas.comp measurable_fst).aemeasurable.prodMk h1)

/-- **The statement itself**, as soon as the charts vanish outside of the closed disk (`Outside`, a fact on the definition
`S05.radialExtension` after its repair, no assumption of mathematics). -/
theorem readout_outside (h0 : Outside) (H : CriticalFK.S44.CritMap_exists) : CriticalFK.S44.CriticalReadout_measurable := by
  intro z hz
  obtain ⟨h1, h2, h3⟩ := readout_clipped H z hz
  refine ⟨?_, h2, h3⟩
  have e : (fun p => clB (S07.cutReadout 2 p)) = S07.cutReadout 2 := by
    funext p
    show (⟨S07.parentComponent p.1, clE (pinchRun 2 p.1 p.2)⟩ : S07.CriticalBranch) = _
    rw [clE_run h0]; rfl
  rwa [e] at h1

end CriticalFK.P463
