import CriticalFK.H20Bounded
import CriticalFK.P567Plan

/-! Gap 4 of the plan of Lemma 9.6 with the reading of bounded tests only. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20
open I01 P567

/-- The kernels of hole, exterior and plateau after a shift, for the tests with BOUNDED support (`H20.RegionKernels`). -/
def Gap4 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), H20.RegionKernels x.val ξ

/-- Since K48 (`I01.supportedPair` with bounded tests) this is Gap 4 of the plan P567, word for word. -/
theorem Gap4_iff : H20.Gap4 ↔ P567.Gap4 := Iff.rfl

end CriticalFK.H20
