import CriticalFK.P03SphereLength
import CriticalFK.S02StatementsSphere

/-! Whole-sphere length and uniqueness from the completed metric realization. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace CriticalFK.P46

/-- The realized punctured length metric has a length completion, whose continuous
distance code is uniquely determined on the dense punctured sphere. -/
theorem P2_16_unique_length_of (h : S02.P2_16_realization) :
    S02.P2_16_unique_length := by
  intro ξ D hD
  have hr := h ξ D hD
  filter_upwards [hr.completion, hr.intrinsic, hr.length] with s hc hi hl
  refine ⟨P03.sphere_length_of_completion _ hc ?_, ?_⟩
  · intro x hx y hy
    exact ((hi x hx y hy).trans (hl x hx y hy)).symm
  · intro d hd
    exact P03.sphere_extension_unique _ hc d hd

end CriticalFK.P46
