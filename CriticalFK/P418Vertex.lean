import CriticalFK.P418Flag
import CriticalFK.P418Inverse

/-! P418: the sampled distance is measurable and its law is a probability on [0,∞), p.212. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.P418
open ST1

theorem sampledDistance_measurable (n : ℕ+) : Measurable (@S22.sampledDistance n) := by
  refine sigma_measurable fun c => ?_
  exact pair_measurable (markFlag_measurable (representative c).1 0)
    (markFlag_measurable (representative c).1 1) (fun t u : ST1.Flag n =>
      (graphDistance (representative c).1.val
        ((vertexGraph (representative c).1.val).connectedComponentMk t.1)
        ((vertexGraph (representative c).1.val).connectedComponentMk u.1) : ℝ))

theorem sampleMeasure_probability (n : ℕ+) : IsProbabilityMeasure (ST1.sampleMeasure n) :=
  P266.sampleMeasure_probability n

theorem sampledDistanceLaw_probability (n : ℕ+) :
    IsProbabilityMeasure (S22.sampledDistanceLaw n) :=
  have := sampleMeasure_probability n
  prob_map (sampledDistance_measurable n).aemeasurable

theorem sampledDistance_nonneg (n : ℕ+) : ∀ᵐ y ∂S22.sampledDistanceLaw n, 0 ≤ y :=
  (ae_map_iff (sampledDistance_measurable n).aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun _ => Nat.cast_nonneg _)

#print axioms sampledDistance_nonneg
end CriticalFK.P418
