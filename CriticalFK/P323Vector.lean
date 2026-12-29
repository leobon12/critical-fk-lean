import CriticalFK.S14StatementsVector
import InteractingSLE.Spec.Exist.Param12LimitGiry

noncomputable section
open MeasureTheory ProbabilityTheory
namespace CriticalFK.P323

/-- Includes the empty underlying space, whose space of probability laws is empty. -/
theorem probabilityMeasure_standardBorel (Y : Type*) [MeasurableSpace Y]
    [StandardBorelSpace Y] : StandardBorelSpace (ProbabilityMeasure Y) := by
  cases isEmpty_or_nonempty Y with
  | inl h =>
    let : IsEmpty (ProbabilityMeasure Y) := ⟨fun μ =>
      (not_nonempty_iff.mpr h) μ.nonempty⟩
    infer_instance
  | inr h => infer_instance

/-- Countable vectors of probability-measure values, with measurable kernel evaluation. -/
theorem KernelVectorBorel_of : S14.KernelVectorBorel := by
  intro A _ V _ _
  have (a : A) : StandardBorelSpace (ProbabilityMeasure (V a)) :=
    probabilityMeasure_standardBorel (V a)
  refine ⟨inferInstance, ?_⟩
  intro X _ k _
  exact measurable_pi_iff.mpr fun a => (k a).measurable.subtype_mk

#print axioms KernelVectorBorel_of
end CriticalFK.P323
