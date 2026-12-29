import CriticalFK.I01StatementsChartReadouts
import Mathlib.Analysis.Complex.Tietze

/-! Tietze extension of the finite chart on any closed Euclidean disk. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P500

theorem exists_plane_extension (R : ℝ) :
    ∃ f : C(ST1.Sphere, ℂ), ∀ z : ℂ, ‖z‖ ≤ R → f (pt z) = z := by
  let K := Metric.closedBall (0 : ℂ) R
  let : CompactSpace K := by dsimp [K]; infer_instance
  let e : K → ST1.Sphere := fun z => pt z.val
  have he : Continuous e := OnePoint.continuous_coe.comp continuous_subtype_val
  have hi : Function.Injective e := by
    intro x y h
    exact Subtype.ext (OnePoint.coe_injective h)
  obtain ⟨g, hg⟩ := (⟨Subtype.val, continuous_subtype_val⟩ : C(K, ℂ)).exists_extension'
    (he.isClosedEmbedding hi)
  refine ⟨g, fun z hz => ?_⟩
  exact congrFun hg ⟨z, by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz⟩

theorem PlaneExtensionExists_of : I01.PlaneExtensionExists := by
  intro R z hz
  unfold I01.planeExtension
  rw [dite_eq_left (exists_plane_extension R)]
  exact (exists_plane_extension R).choose_spec z hz

end CriticalFK.P500
