import CriticalFK.I01StatementsFinite
import CriticalFK.P266Measure
import CriticalFK.P70Colored

/-! P502: normalization of the decorated finite experiment and its exact Tutte map. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P502
open I01

theorem seedLaw_probability : IsProbabilityMeasure seedLaw := by
  refine ⟨?_⟩
  simp [seedLaw]

theorem seedsLaw_probability : IsProbabilityMeasure seedsLaw := by
  letI := seedLaw_probability
  unfold seedsLaw
  infer_instance

theorem FiniteProbability_of : I01.FiniteProbability := by
  intro n
  letI : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size n)) :=
    P266.sampleMeasure_probability (ST4.size n)
  letI := seedsLaw_probability
  unfold finiteLaw
  infer_instance

theorem TutteRealization_of : I01.TutteRealization := by
  intro n x
  obtain ⟨T, hT, _⟩ := tutte_spec x
    ⟨_, P70.tutteSphere_relation (ST1.representative x.1.1)⟩
  exact ⟨T, hT⟩

#print axioms FiniteProbability_of
#print axioms TutteRealization_of
end CriticalFK.P502
