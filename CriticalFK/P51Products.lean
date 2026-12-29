import CriticalFK.P51Sampling
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P51

/-- A finite product of finite random measures is a measurable random measure. -/
theorem measurable_piMeasures {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {E : ι → Type} [∀ i, MeasurableSpace (E i)]
    {M : ∀ i, X → Measure (E i)} (hm : ∀ i, Measurable (M i))
    [∀ i x, IsFiniteMeasure (M i x)] :
    Measurable (fun x => Measure.pi (fun i => M i x)) := by
  apply Measurable.measure_of_isPiSystem (generateFrom_pi).symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe (hs i (mem_univ i))).comp (hm i)
  · simp only [Measure.pi_univ]
    exact Finset.measurable_prod _ fun i _ =>
      (Measure.measurable_coe MeasurableSet.univ).comp (hm i)

theorem bind_univ_le_one {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    {P : Measure X} [IsProbabilityMeasure P] {M : X → Measure E}
    (hm : Measurable M) (h1 : ∀ x, M x univ ≤ 1) : P.bind M univ ≤ 1 := by
  rw [Measure.bind_apply MeasurableSet.univ hm.aemeasurable]
  calc (∫⁻ x, M x univ ∂P) ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂P := lintegral_mono h1
    _ = 1 := by simp

/-- Mixing independent random measures commutes with their finite product. -/
theorem bind_pi {ι : Type} [Fintype ι] {X E : ι → Type}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (E i)]
    (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
    (M : ∀ i, X i → Measure (E i)) (hm : ∀ i, Measurable (M i))
    (h1 : ∀ i x, M i x univ ≤ 1) :
    (Measure.pi P).bind (fun x => Measure.pi (fun i => M i (x i))) =
      Measure.pi (fun i => (P i).bind (M i)) := by
  letI : ∀ i x, IsFiniteMeasure (M i x) := fun i x =>
    ⟨(h1 i x).trans_lt ENNReal.one_lt_top⟩
  letI : ∀ i, IsFiniteMeasure ((P i).bind (M i)) := fun i =>
    ⟨(bind_univ_le_one (hm i) (h1 i)).trans_lt ENNReal.one_lt_top⟩
  letI : ∀ i (x : ∀ i, X i), IsFiniteMeasure (M i (x i)) := fun i x =>
    ⟨(h1 i (x i)).trans_lt ENNReal.one_lt_top⟩
  have hmp : Measurable (fun x : ∀ i, X i => Measure.pi (fun i => M i (x i))) :=
    measurable_piMeasures (X := ∀ i, X i) (M := fun i x => M i (x i))
      (fun i => (hm i).comp (measurable_pi_apply i))
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) hmp.aemeasurable]
  simp only [Measure.pi_pi]
  let f : ∀ i, X i → ℝ≥0∞ := fun i x => M i x (s i)
  have hf (i : ι) : Measurable (f i) := (Measure.measurable_coe (hs i)).comp (hm i)
  have hi := iIndepFun_pi (μ := P) (fun i => (hf i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi
    (fun i => (hf i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Measure.bind_apply (hs i) (hm i).aemeasurable]
  exact (measurePreserving_eval P i).lintegral_comp (hf i)

/-- Absolute continuity of a mixture follows from absolute continuity of its
base law and its fibers, with the exceptional fibers kept almost surely. -/
theorem bind_absolutelyContinuous {X E : Type} [MeasurableSpace X] [MeasurableSpace E]
    {P Q : Measure X} {M N : X → Measure E}
    (hpq : P ≪ Q) (hm : Measurable M) (hn : Measurable N)
    (hac : ∀ᵐ x ∂P, M x ≪ N x) : P.bind M ≪ Q.bind N := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hzero
  rw [Measure.bind_apply hA hn.aemeasurable] at hzero
  have hz : ∀ᵐ x ∂Q, N x A = 0 :=
    (lintegral_eq_zero_iff (show Measurable (fun x => N x A) from
      (Measure.measurable_coe hA).comp hn)).mp hzero
  rw [Measure.bind_apply hA hm.aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hpq.ae_le hz, hac] with x hx hxn
  exact hxn hx

#print axioms bind_pi
#print axioms bind_absolutelyContinuous

end CriticalFK.P51
