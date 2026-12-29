import CriticalFK.P03RegularChart
import Mathlib.Topology.Algebra.Module.Cardinality

/-! A finite exceptional set does not affect equality of continuous sphere codes. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P03

theorem sphere_finite_compl_dense (F : Set ST2.Sphere) (hF : F.Finite) : Dense Fᶜ := by
  have hB : (pt ⁻¹' F).Finite := hF.preimage OnePoint.coe_injective.injOn
  have hden : DenseRange (Subtype.val : ↥((pt ⁻¹' F)ᶜ) → ℂ) := by
    change Dense (range (Subtype.val : ↥((pt ⁻¹' F)ᶜ) → ℂ))
    rw [Subtype.range_coe]
    exact hB.countable.dense_compl (𝕜 := ℝ)
  apply (OnePoint.denseRange_coe.comp hden OnePoint.continuous_coe).mono
  rintro _ ⟨z, rfl⟩
  exact z.2

theorem sphereDistance_eq_off_finite (c d : ST2.SphereDistance)
    (F : Set ST2.Sphere) (hF : F.Finite)
    (he : ∀ x ∉ F, ∀ y ∉ F, c (x, y) = d (x, y)) : c = d := by
  have hden : DenseRange (Subtype.val : ↥(Fᶜ) → ST2.Sphere) := by
    change Dense (range (Subtype.val : ↥(Fᶜ) → ST2.Sphere))
    rw [Subtype.range_coe]
    exact sphere_finite_compl_dense F hF
  apply DFunLike.coe_injective
  apply (hden.prodMap hden).equalizer c.continuous d.continuous
  funext xy
  exact he xy.1 xy.1.2 xy.2 xy.2.2

end CriticalFK.P03
