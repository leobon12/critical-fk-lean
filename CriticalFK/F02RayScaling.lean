import CriticalFK.F02ContourDefinitions
import CriticalFK.F02PolarGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Reparametrization of logarithmic rays by radius, and then by the
rescaled radius `t = n r`. -/

noncomputable section

open Complex Set
open scoped Interval

namespace CriticalFK.F02

theorem rayIntegral_eq_radius_integral {f : ℂ → ℂ} {center : ℂ} {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn (fun r => f (center + polarPoint r θ)) (uIcc a b)) :
    rayIntegral f center (Real.log a) (Real.log b) θ =
      ∫ r : ℝ in a..b, exp ((θ : ℂ) * I) * f (center + polarPoint r θ) := by
  have him : Real.exp '' uIcc (Real.log a) (Real.log b) ⊆ uIcc a b := by
    simpa only [Real.exp_log ha, Real.exp_log hb] using
      Real.exp_monotone.image_uIcc_subset (a := Real.log a) (b := Real.log b)
  have hg : ContinuousOn (fun r => exp ((θ : ℂ) * I) * f (center + polarPoint r θ))
      (Real.exp '' uIcc (Real.log a) (Real.log b)) :=
    (continuousOn_const.mul hf).mono him
  have h := intervalIntegral.integral_deriv_smul_comp'
    (fun x (_ : x ∈ uIcc (Real.log a) (Real.log b)) => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn hg
  rw [Real.exp_log ha, Real.exp_log hb] at h
  convert! h using 1
  apply intervalIntegral.integral_congr
  intro x hx
  simp only [rayIntegral, Function.comp_def, real_smul, polarPoint, exp_add, ofReal_exp]
  ring

theorem radius_integral_rescale (g : ℝ → ℂ) {N : ℝ} (hN : N ≠ 0) (a b : ℝ) :
    (∫ r in a..b, g r) = (N : ℂ)⁻¹ * ∫ t in N * a..N * b, g (t / N) := by
  have h := intervalIntegral.integral_comp_div g hN (a := N * a) (b := N * b)
  rw [mul_div_cancel_left₀ _ hN, mul_div_cancel_left₀ _ hN] at h
  rw [h, real_smul]
  simp [ofReal_ne_zero.mpr hN]

end CriticalFK.F02
