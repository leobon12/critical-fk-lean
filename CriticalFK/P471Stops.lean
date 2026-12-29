import CriticalFK.P470Path
import CriticalFK.P470Kern
import CriticalFK.P158Mass
import CriticalFK.S07DefsCanonical
import CriticalFK.P156Readout
import CriticalFK.P231Tests

/-! Stopping times of the lengths as functions of the path, good marks and areas of the disks of the kernel, and the marked law on another sample
space. These are the lemmas of the same names of `P470Stops` and `P470Ae` (they do not need the exploration of those files). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07
open P470 (Agree)

/-- An exploration with prescribed lengths. -/
def eOf (v : LengthPath) : E := ⟨emptyGeometry, v, 0, fun _ => none, fun _ => none⟩

theorem past_mem {t : ℝ≥0} {A : Set E} (h : MeasurableSet[lengthPast t] A) :
    ∃ S : Set (ℝ≥0 → Split), MeasurableSet S ∧ ∀ e : E, e ∈ A ↔ stoppedPath e.lengths t ∈ S := by
  obtain ⟨S, hS, rfl⟩ := h
  exact ⟨S, hS, fun _ => Iff.rfl⟩

theorem stopped_agree {r : ℝ≥0} {v v' : LengthPath} (h : Agree r v v') : stoppedPath v r = stoppedPath v' r :=
  funext fun s => h _ (min_le_right s r)

/-- A stopping time of the lengths is seen by the path up to any later time. -/
theorem stop_local {τ : E → ℝ≥0} (hτ : IsLengthStop τ) {e e' : E} {r : ℝ≥0} (h : τ e < r) (k : Agree r e.lengths e'.lengths) : τ e' = τ e := by
  have key : ∀ t < r, (τ e ≤ t ↔ τ e' ≤ t) := fun t ht => by
    have h1 : MeasurableSet[lengthPast r] {e : E | τ e ≤ t} := MeasurableSpace.measurableSet_iInf.1 (hτ t) ⟨r, ht⟩
    obtain ⟨S, -, hS⟩ := past_mem h1
    have h2 := hS e
    have h3 := hS e'
    rw [stopped_agree k] at h2
    exact h2.trans h3.symm
  have h1 := (key _ h).1 le_rfl
  exact le_antisymm h1 ((key _ (h1.trans_lt h)).2 le_rfl)

theorem stop_same {τ : E → ℝ≥0} (hτ : IsLengthStop τ) (e : E) : τ (eOf e.lengths) = τ e :=
  stop_local hτ (lt_add_of_pos_right _ one_pos) fun _ _ => rfl

theorem measurable_stopped (r : ℝ≥0) : Measurable fun v : LengthPath => stoppedPath v r :=
  Measurable.of_eval fun _ => P104.measurable_eval measurable_id measurable_const

theorem stop_meas {τ : E → ℝ≥0} (hτ : IsLengthStop τ) : Measurable fun v : LengthPath => τ (eOf v) := by
  refine measurable_of_Iic fun t => ?_
  have h1 : MeasurableSet[lengthPast (t + 1)] {e : E | τ e ≤ t} := MeasurableSpace.measurableSet_iInf.1 (hτ t) ⟨t + 1, lt_add_of_pos_right _ one_pos⟩
  obtain ⟨S, hS, h2⟩ := past_mem h1
  have e : (fun v : LengthPath => τ (eOf v)) ⁻¹' Iic t = (fun v : LengthPath => stoppedPath v (t + 1)) ⁻¹' S := by
    ext v; exact h2 (eOf v)
  rw [e]; exact measurable_stopped _ hS

theorem on_mono {Ω : Type*} [MeasurableSpace Ω] {γ : ℝ} {μ : Measure Ω} {X : Ω → E} {τ : E → ℝ≥0} {p q : MeasurableSpace E} (h : p ≤ q)
    (H : MarkedFactorizationOn γ μ X τ q) : MarkedFactorizationOn γ μ X τ p :=
  fun n pick hp hi F a1 a2 a3 G b1 b2 b3 A hA hj => H n pick (hp.mono h le_rfl) hi F a1 a2 a3 G b1 b2 b3 A (h _ hA) hj

theorem const_stop (t : ℝ≥0) : IsLengthStop fun _ : E => t := fun s => by
  by_cases h : t ≤ s
  · rw [show {e : E | t ≤ s} = univ from eq_univ_of_forall fun _ => h]; exact @MeasurableSet.univ _ (lengthRightPast s)
  · rw [show {e : E | t ≤ s} = ∅ from eq_empty_of_forall_notMem fun _ k => h k]; exact @MeasurableSet.empty _ (lengthRightPast s)

theorem past_le (t : ℝ≥0) : (lengthPast t : MeasurableSpace E) ≤ lengthStopPast fun _ => t := by
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨Prod.snd ⁻¹' S, measurable_snd hS, rfl⟩

/-- Marks and area of almost every disk of the kernel. -/
theorem J_marks_fine {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂J 2 z, P112.Marks d ∧ P158.Fine d.1.1 := by
  obtain ⟨A, hAm, hAF, -, hA⟩ := P470.exists_fine
  have h2 : ∀ᵐ d ∂J 2 z, P158.Fine d.1.1 := by
    have h := P158.K_fine (add_pos hz.1 hz.2)
    have e : (J 2 z).map Prod.fst = K 2 (z.1 + z.2) := P91.prescribed_fst _
    rw [← e] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  filter_upwards [P470.parent_ae hAm hAF hA hz, h2] with d h k
  exact ⟨⟨h.src, h.tgt, h.ne⟩, k⟩

theorem full_map {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → Y} {X : Y → CriticalBranch} (hf : AEMeasurable f μ)
    (hX : AEMeasurable X (μ.map f)) (h : FullMarkedLaw (μ.map f) X) : FullMarkedLaw μ fun ω => X (f ω) := by
  intro n pick hp hi F hF hFi hF1 A hA hj
  have hb : AEMeasurable (fun y => branchPath (X y)) (μ.map f) := measurable_branchPath.comp_aemeasurable hX
  have hq : ∀ i, Measurable fun v => pick v i := fun i => measurable_pi_iff.1 hp i
  have hN : NullMeasurableSet ((fun y => branchPath (X y)) ⁻¹' A) (μ.map f) := hb.nullMeasurable hA
  have hE : AEMeasurable (fun y => (X y).exploration) (μ.map f) := P231.measurable_explore.comp_aemeasurable hX
  have m1 : AEMeasurable (fun y => ∏ i, branchJumpPayload (X y) (pick (branchPath (X y)) i) (F i)) (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have m3 : Measurable fun e : S05.E => ((e.lifetime, e.lengths) : CornerPath) := P231.measurable_parts.snd.snd.fst.prodMk P231.measurable_parts.snd.fst
    have m4 : Measurable fun e : S05.E => ((pick (e.lifetime, e.lengths) i).1, S07.toBool (pick (e.lifetime, e.lengths) i).2) :=
      ((hq i).comp m3).fst.prodMk ((measurable_from_top (f := S07.toBool)).comp ((hq i).comp m3).snd)
    exact (P104.measurable_payload m4 (hF i)).comp_aemeasurable hE
  have m2 : AEMeasurable (fun y => ∏ i, branchJumpKernel (X y) (pick (branchPath (X y)) i) (F i)) (μ.map f) := by
    refine Finset.aemeasurable_fun_prod _ fun i _ => ?_
    have h1 : Measurable fun s : ℝ => ∫⁻ d, F i d ∂K 2 s := (Measure.measurable_lintegral (hF i)).comp (P101.measurable_K (Or.inr rfl))
    have h2 : Measurable fun v : CornerPath => |sideJump v (pick v i).2 (pick v i).1| := by
      have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (pick v i).1 := fun a =>
        (P156.measurable_sideJump a).comp (measurable_id.prodMk (hq i).fst)
      have h4 : (fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1) =
          fun v => if (pick v i).2 = .left then sideJump v .left (pick v i).1 else sideJump v .right (pick v i).1 := by
        funext v
        rcases h5 : (pick v i).2 with _ | _ <;> simp
      have h6 : Measurable fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1 := by
        rw [h4]
        exact Measurable.ite ((hq i).snd (measurableSet_singleton _)) (h3 _) (h3 _)
      exact h6.abs
    exact (h1.comp h2).comp_aemeasurable hb
  have h3 := h n pick hp hi F hF hFi hF1 A hA hj
  rw [(P104.setLIntegral_map_ae hf hN m1).2, (P104.setLIntegral_map_ae hf hN m2).2] at h3
  exact h3

#print axioms stop_local
#print axioms J_marks_fine
#print axioms full_map
end CriticalFK.P471
