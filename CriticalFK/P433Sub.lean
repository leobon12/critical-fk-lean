import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! P433: the change of variables from heights to lengths. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P433

/-- `m = k log (c x)`. -/
theorem height_sub {k c : ℝ} (hk : 0 < k) (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ m, g m = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (k / x) * g (k * Real.log (c * x)) := by
  have himg : (fun x : ℝ => k * Real.log (c * x)) '' Ioi 0 = univ := by
    refine eq_univ_of_forall fun m => ⟨Real.exp (m / k) / c, div_pos (Real.exp_pos _) hc, ?_⟩
    show k * Real.log (c * (Real.exp (m / k) / c)) = m
    rw [mul_div_cancel₀ _ hc.ne', Real.log_exp]; field_simp
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => k * Real.log (c * x)) (k / x) (Ioi 0) x := fun x hx => by
    have hx : 0 < x := hx
    have h1 : HasDerivAt (fun x : ℝ => c * x) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 := ((h1.log (mul_pos hc hx).ne').const_mul k).hasDerivWithinAt (s := Ioi 0)
    have e : k / x = k * (c / (c * x)) := by
      have h3 := hx.ne'
      have h4 := hc.ne'
      field_simp
    rw [e]; exact h2
  have hi : InjOn (fun x : ℝ => k * Real.log (c * x)) (Ioi 0) := fun x hx y hy h => by
    have h1 : Real.log (c * x) = Real.log (c * y) := mul_left_cancel₀ hk.ne' h
    have h2 := Real.log_injOn_pos (mul_pos hc hx : 0 < c * x) (mul_pos hc hy : 0 < c * y) h1
    exact mul_left_cancel₀ hc.ne' h2
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi g
  rw [himg, Measure.restrict_univ] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  simp only [abs_of_pos (div_pos hk hx)]

end CriticalFK.P433
