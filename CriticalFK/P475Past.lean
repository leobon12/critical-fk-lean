import CriticalFK.P475Nodes
import CriticalFK.P104Meas

/-! P475: **what the length past sees**: a time, an event or a choice which is measurable for the past of the length path is a function of the
length path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05

/-- The times and pasts of `S07.MarkedPastLaw`. -/
structure Pst (τ : E → ℝ≥0) (past : MeasurableSpace E) : Prop where
  le : ∀ A : Set E, MeasurableSet[past] A → MeasurableSet[instMeasurableSpaceExploration] A
  meas : Measurable[instMeasurableSpaceExploration] τ
  time : ∀ e e' : E, e.lengths = e'.lengths → τ e = τ e'
  event : ∀ A : Set E, MeasurableSet[past] A → ∀ e e' : E, e.lengths = e'.lengths → (e ∈ A ↔ e' ∈ A)
  val : ∀ Q : Set Split, MeasurableSet Q → MeasurableSet[past] {e : E | e.lengths.val (τ e) ∈ Q}

theorem Pst.choice {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : E → Y}
    (hf : Measurable[past] f) {e e' : E} (h : e.lengths = e'.lengths) : f e = f e' :=
  ((H.event _ (hf (measurableSet_singleton (f e))) e e' h).1 rfl).symm

theorem comap_event {Y : Type} [MeasurableSpace Y] {f : E → Y} {A : Set E} (hA : MeasurableSet[MeasurableSpace.comap f inferInstance] A) {e e' : E}
    (h : f e = f e') : e ∈ A ↔ e' ∈ A := by
  obtain ⟨B, -, rfl⟩ := hA
  show f e ∈ B ↔ f e' ∈ B
  rw [h]

theorem stopped_meas {τ : E → ℝ≥0} (hτ : Measurable τ) : Measurable fun e : E => stoppedPath e.lengths (τ e) :=
  measurable_pi_iff.2 fun _ => P104.measurable_eval P114.measurable_lengths (measurable_const.min hτ)

theorem pst_const (t : ℝ≥0) : Pst (fun _ => t) (lengthPast t) := by
  have h0 : Measurable fun e : E => stoppedPath e.lengths t := stopped_meas (τ := fun _ => t) measurable_const
  refine ⟨fun A hA => h0.comap_le _ hA, measurable_const, fun _ _ _ => rfl, fun A hA e e' h => ?_, fun Q hQ => ?_⟩
  · exact comap_event hA (by rw [h])
  · refine ⟨{z | z t ∈ Q}, (measurable_pi_apply t) hQ, ?_⟩
    ext e
    show stoppedPath e.lengths t t ∈ Q ↔ e.lengths.val t ∈ Q
    unfold stoppedPath; rw [min_self]

theorem pst_stop {τ : E → ℝ≥0} (h : IsLengthStop τ) : Pst τ (lengthStopPast τ) := by
  have h1 : ∀ t, MeasurableSet[lengthPast (t + 1)] {e | τ e ≤ t} := fun t =>
    MeasurableSpace.measurableSet_iInf.1 (h t) ⟨t + 1, lt_add_of_pos_right _ one_pos⟩
  have hm : Measurable τ := measurable_of_Iic fun t => by
    have h2 : MeasurableSet {e | τ e ≤ t} := (pst_const (t + 1)).le _ (h1 t)
    exact h2
  have hle : ∀ e e' : E, e.lengths = e'.lengths → τ e ≤ τ e' := fun e e' he =>
    ((pst_const _).event _ (h1 (τ e')) e e' he).2 (show τ e' ≤ τ e' from le_rfl)
  have ht : ∀ e e' : E, e.lengths = e'.lengths → τ e = τ e' := fun e e' he => le_antisymm (hle e e' he) (hle e' e he.symm)
  have h3 : Measurable fun e : E => (τ e, stoppedPath e.lengths (τ e)) := hm.prodMk (stopped_meas hm)
  refine ⟨fun A hA => h3.comap_le _ hA, hm, ht, fun A hA e e' he => ?_, fun Q hQ => ?_⟩
  · exact comap_event hA (by rw [ht e e' he, he])
  · -- the stopped path at late integers
    let _ : MeasurableSpace E := lengthStopPast τ
    have k1 : Measurable fun e : E => (τ e, stoppedPath e.lengths (τ e)) := comap_measurable _
    have k2 : Measurable fun e : E => e.lengths.val (τ e) := by
      refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (e : E) => stoppedPath e.lengths (τ e) (n : ℝ≥0))
        (fun n => (measurable_pi_apply _).comp k1.snd) (tendsto_pi_nhds.2 fun e => ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge (τ e)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      show e.lengths.val (τ e) = e.lengths.val (min _ _)
      rw [min_eq_right (hN.trans (by exact_mod_cast hn))]
    exact k2 hQ

end CriticalFK.P475
