import CriticalFK.F02Scaling
import CriticalFK.F02HankelContour
import CriticalFK.F02PolarGeometry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential decay of the fixed outer arc relative to every transfer
scale, including scales with negative logarithmic exponents. -/

noncomputable section

open Complex Filter Set
open scoped Topology Interval

namespace CriticalFK.F02

theorem inverse_coefficientScale_bound (α β : ℝ) {n : ℕ}
    (hn : 1 ≤ (n : ℝ)) (hlog : 1 ≤ Real.log n) :
    (coefficientScale α β n)⁻¹ ≤ (n : ℝ) ^ (|α| + 1 + |β|) := by
  have hn0 : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn
  have hL : 0 < Real.log n := lt_of_lt_of_le zero_lt_one hlog
  have hlogle : Real.log n ≤ (n : ℝ) := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hlogInv : (Real.log n)⁻¹ ≤ (n : ℝ) :=
    (inv_le_one_of_one_le₀ hlog).trans hn
  have hb := rpow_bound_by_base_and_inverse hL hlogle hlogInv (-β)
  rw [abs_neg] at hb
  have ha := Real.rpow_le_rpow_of_exponent_le hn
    (show α + 1 ≤ |α| + 1 by linarith [le_abs_self α])
  rw [coefficientScale, mul_inv, ← Real.rpow_neg hn0.le, ← Real.rpow_neg hL.le]
  rw [show -(-α - 1) = α + 1 by ring, Real.rpow_add hn0 (|α| + 1) |β|]
  exact mul_le_mul ha hb (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hn0.le _)

theorem geometric_div_coefficientScale_limit (α β : ℝ) {r : ℝ} (hr : 1 < r) :
    Tendsto (fun n : ℕ => (r ^ n)⁻¹ / coefficientScale α β n) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (|α| + 1 + |β|) (Real.log r) (Real.log_pos hr)).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    exact div_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _))
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Real.log_pos hn').le _))
  · have he : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
    filter_upwards [eventually_ge_atTop 1, he] with n hn hlog
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hb := inverse_coefficientScale_bound α β hn' hlog
    have heq : (r ^ n)⁻¹ = Real.exp (-Real.log r * n) := by
      rw [neg_mul, Real.exp_neg, mul_comm (Real.log r), Real.exp_nat_mul,
        Real.exp_log (by linarith : 0 < r)]
    rw [div_eq_mul_inv, heq, mul_comm]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)

theorem outer_arc_kernel_bound {f : ℂ → ℂ} {r u v M : ℝ} (hr : 0 < r)
    (hf : ∀ t ∈ uIoc u v, ‖f (polarPoint r t)‖ ≤ M) (n : ℕ) :
    ‖arcIntegral (fun z => f z / z ^ (n + 1)) 0 (Real.log r) u v‖ ≤
      M * |v - u| / r ^ n := by
  have h := norm_arcIntegral_le (f := fun z => f z / z ^ (n + 1)) (center := 0)
    (a := Real.log r) (u := u) (v := v) (M := M / r ^ (n + 1)) (by
    intro t ht
    simp only [zero_add, exp_log_radius hr, norm_div, norm_pow, norm_polarPoint hr.le]
    exact div_le_div_of_nonneg_right (hf t ht) (pow_nonneg hr.le _)
    )
  rw [Real.exp_log hr] at h
  convert h using 1
  field_simp
  ring

end CriticalFK.F02
