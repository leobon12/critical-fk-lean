import CriticalFK.F02ContourDefinitions

/-! Exact contour deformation between two radii in an annular sector.
It is proved by Cauchy–Goursat on the logarithmic rectangle, with the
Jacobian of the exponential parametrization retained explicitly.
-/

noncomputable section

open Complex Set
open scoped Interval

namespace CriticalFK.F02

/-- Cauchy–Goursat for the four actual pieces of an annular sector. -/
theorem sectorBoundaryIntegral_eq_zero {f : ℂ → ℂ} {U : Set ℂ}
    {center : ℂ} {a b u v : ℝ}
    (hf : DifferentiableOn ℂ f U)
    (hmap : MapsTo (fun w => center + exp w) (uIcc a b ×ℂ uIcc u v) U) :
    sectorBoundaryIntegral f center a b u v = 0 := by
  let g : ℂ → ℂ := fun w => exp w * f (center + exp w)
  have hd : DifferentiableOn ℂ g (uIcc a b ×ℂ uIcc u v) :=
    differentiable_exp.differentiableOn.mul
      (hf.comp (differentiable_exp.const_add center).differentiableOn hmap)
  have h := integral_boundary_rect_eq_zero_of_differentiableOn g
    (⟨a, u⟩ : ℂ) (⟨b, v⟩ : ℂ) hd
  simpa only [sectorBoundaryIntegral, rayIntegral, arcIntegral, g, smul_eq_mul] using h

/-- Rearranged form: moving the inner radius to the outer radius adds the
two radial pieces, with their correct orientations. -/
theorem arcIntegral_deform {f : ℂ → ℂ} {U : Set ℂ}
    {center : ℂ} {a b u v : ℝ}
    (hf : DifferentiableOn ℂ f U)
    (hmap : MapsTo (fun w => center + exp w) (uIcc a b ×ℂ uIcc u v) U) :
    arcIntegral f center a u v = rayIntegral f center a b u -
      rayIntegral f center a b v + arcIntegral f center b u v := by
  have h := sectorBoundaryIntegral_eq_zero hf hmap
  exact (sub_eq_zero.mp h).symm

/-- Length-times-supremum bound on any circular part of the contour.
Integrability need not be postulated: the estimate for a bounded integrand
is also valid for the totalized Bochner integral. -/
theorem norm_arcIntegral_le {f : ℂ → ℂ} {center : ℂ} {a u v M : ℝ}
    (hM : ∀ y ∈ uIoc u v, ‖f (center + exp ((a : ℂ) + y * I))‖ ≤ M) :
    ‖arcIntegral f center a u v‖ ≤ Real.exp a * M * |v - u| := by
  rw [arcIntegral, norm_mul, norm_I, one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  rw [norm_mul, norm_exp]
  simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero,
    zero_mul, sub_zero, add_zero]
  exact mul_le_mul_of_nonneg_left (hM y hy) (Real.exp_nonneg a)

end CriticalFK.F02
