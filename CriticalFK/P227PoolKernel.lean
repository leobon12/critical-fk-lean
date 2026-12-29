import CriticalFK.S11DefsPools
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! The endpoint law is a measurable function of the boundary measure. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

variable {T : Type*} [MeasurableSpace T] {E : Type*} [MeasurableSpace E]

instance seed_prob (e₀ : E) (ν : Measure E) : IsProbabilityMeasure (seedLaw e₀ ν) := by
  unfold seedLaw
  split_ifs with h
  · exact ⟨by
      rw [lengthSampling, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne⟩
  · infer_instance

theorem measurable_seedLaw (e₀ : E) {ν : T → Measure E} (hν : Measurable ν) :
    Measurable fun t => seedLaw e₀ (ν t) := by
  have hc : ∀ {B : Set E}, MeasurableSet B → Measurable fun t => ν t B :=
    fun hB => (Measure.measurable_coe hB).comp hν
  unfold seedLaw
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_lt measurable_const (hc MeasurableSet.univ)).inter
      (measurableSet_lt (hc MeasurableSet.univ) measurable_const)
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [lengthSampling, Measure.smul_apply, smul_eq_mul]
    exact (hc MeasurableSet.univ).inv.mul (hc hB)

/-- Infinite products depend measurably on their factors. -/
theorem measurable_infinitePi {ι : Type*} [Countable ι] {ν : ι → T → Measure E}
    (hν : ∀ i, Measurable (ν i)) (hp : ∀ i t, IsProbabilityMeasure (ν i t)) :
    Measurable fun t => Measure.infinitePi (fun i : ι => ν i t) := by
  have : ∀ t, IsProbabilityMeasure (Measure.infinitePi (fun i : ι => ν i t)) := fun t => inferInstance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := squareCylinders (fun _ : ι => {s : Set E | MeasurableSet s}))
    (generateFrom_squareCylinders).symm
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      fun _ => MeasurableSet.univ) ?_
  rintro _ ⟨s, B, hB, rfl⟩
  have hB' : ∀ i ∈ s, MeasurableSet (B i) := fun i hi => hB i (mem_univ i)
  have he : (fun t => Measure.infinitePi (fun i : ι => ν i t) ((s : Set ι).pi B)) =
      fun t => ∏ i ∈ s, ν i t (B i) := funext fun t => Measure.infinitePi_pi _ hB'
  rw [he]
  exact Finset.measurable_prod _ fun i hi => (Measure.measurable_coe (hB' i hi)).comp (hν i)

/-- Source and target pool of one caller, from its boundary measure. -/
def endpointLaw (e₀ : E) (ν : Measure E) : Measure (E × (ℕ → E)) :=
  (seedLaw e₀ ν).prod (densePoolLaw e₀ ν)

instance endpointLaw_prob (e₀ : E) (ν : Measure E) : IsProbabilityMeasure (endpointLaw e₀ ν) := by
  have : IsProbabilityMeasure (densePoolLaw e₀ ν) := by unfold densePoolLaw; infer_instance
  unfold endpointLaw; infer_instance

theorem measurable_endpointLaw (e₀ : E) {ν : T → Measure E} (hν : Measurable ν) :
    Measurable fun t => endpointLaw e₀ (ν t) := by
  have h1 := measurable_seedLaw e₀ hν
  have h2 : Measurable fun t => densePoolLaw e₀ (ν t) :=
    measurable_infinitePi (fun _ => h1) fun _ t => inferInstance
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨A, hA, B, hB, rfl⟩
  have he : (fun t => endpointLaw e₀ (ν t) (A ×ˢ B)) =
      fun t => seedLaw e₀ (ν t) A * densePoolLaw e₀ (ν t) B := funext fun t => by
    have : IsProbabilityMeasure (densePoolLaw e₀ (ν t)) := by
      unfold densePoolLaw; infer_instance
    exact Measure.prod_prod _ _
  rw [he]
  have hA' : MeasurableSet A := hA
  have hB' : MeasurableSet B := hB
  exact ((Measure.measurable_coe hA').comp h1).mul ((Measure.measurable_coe hB').comp h2)

/-- The endpoint law as a kernel. -/
def endpointKernel (e₀ : E) {ν : T → Measure E} (hν : Measurable ν) :
    Kernel T (E × (ℕ → E)) := ⟨_, measurable_endpointLaw e₀ hν⟩

instance (e₀ : E) {ν : T → Measure E} (hν : Measurable ν) :
    IsMarkovKernel (endpointKernel e₀ hν) := ⟨fun t => endpointLaw_prob e₀ (ν t)⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.measurable_endpointLaw
