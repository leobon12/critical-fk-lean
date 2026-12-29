import CriticalFK.F02Domain

/-! Bounds for logarithmic powers after the Hankel rescaling. In particular,
negative logarithmic powers are controlled uniformly up to the outer end
of a local ray, without assuming their exponent is nonnegative. -/

noncomputable section

open Complex

namespace CriticalFK.F02

theorem rpow_bound_by_base_and_inverse {x M : ℝ} (hx : 0 < x)
    (hupper : x ≤ M) (hlower : x⁻¹ ≤ M) (β : ℝ) : x ^ β ≤ M ^ |β| := by
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ]
    exact Real.rpow_le_rpow hx.le hupper hβ
  · have he : x ^ β = (x⁻¹) ^ (-β) := by rw [← Real.rpow_neg_eq_inv_rpow, neg_neg]
    rw [abs_of_neg (lt_of_not_ge hβ), he]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hx.le) hlower (neg_nonneg.mpr (le_of_not_ge hβ))

theorem logarithmic_radius_bounds {N r : ℝ} (hN : 0 < N) (hr : 0 < r)
    (hNr : 1 ≤ N * r) (hr' : r ≤ Real.exp (-1)) :
    1 ≤ -Real.log r ∧ -Real.log r ≤ Real.log N ∧
      Real.log N ≤ (-Real.log r) * (N * r) := by
  have hlr : 1 ≤ -Real.log r := by
    have h := Real.log_le_log hr hr'
    rw [Real.log_exp] at h
    linarith
  have hlprod : Real.log (N * r) = Real.log N + Real.log r :=
    Real.log_mul hN.ne' hr.ne'
  have hlN : -Real.log r ≤ Real.log N := by
    have h := Real.log_nonneg hNr
    rw [hlprod] at h
    linarith
  refine ⟨hlr, hlN, ?_⟩
  have h := Real.log_le_sub_one_of_pos (mul_pos hN hr)
  rw [hlprod] at h
  nlinarith [mul_nonneg (show 0 ≤ -Real.log r - 1 by linarith) (sub_nonneg.mpr hNr)]

theorem norm_log_bounds {w : ℂ} (hw : 0 < ‖w‖) (hw' : ‖w‖ ≤ Real.exp (-1)) :
    -Real.log ‖w‖ ≤ ‖log w‖ ∧ ‖log w‖ ≤ -Real.log ‖w‖ + Real.pi := by
  have hn : Real.log ‖w‖ ≤ 0 := by
    have h := Real.log_le_log hw hw'
    rw [Real.log_exp] at h
    linarith
  have hlo := abs_re_le_norm (log w)
  have hhi := norm_le_abs_re_add_abs_im (log w)
  simp only [log_re, log_im, abs_of_nonpos hn] at hlo hhi
  exact ⟨hlo, by linarith [abs_arg_le_pi w]⟩

theorem normalized_log_power_bound {N : ℝ} {w : ℂ}
    (hN : 0 < N) (hw : 0 < ‖w‖) (hNw : 1 ≤ N * ‖w‖)
    (hw' : ‖w‖ ≤ Real.exp (-1)) (β : ℝ) :
    (‖log w‖ / Real.log N) ^ β ≤
      (1 + Real.pi) ^ |β| * (N * ‖w‖) ^ |β| := by
  obtain ⟨hl, hlN, hlT⟩ := logarithmic_radius_bounds hN hw hNw hw'
  obtain ⟨hlo, hhi⟩ := norm_log_bounds hw hw'
  have hL : 0 < Real.log N := by linarith
  have hu : 0 < ‖log w‖ := by linarith
  have hq : 0 < ‖log w‖ / Real.log N := div_pos hu hL
  have hupper : ‖log w‖ / Real.log N ≤ 1 + Real.pi := by
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_nonneg Real.pi_pos.le (show 0 ≤ Real.log N - 1 by linarith)]
  have hlower : (‖log w‖ / Real.log N)⁻¹ ≤ N * ‖w‖ := by
    rw [inv_div]
    apply (div_le_iff₀ hu).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (mul_nonneg hN.le hw.le)]
  have hK : 1 ≤ 1 + Real.pi := by linarith [Real.pi_pos]
  have hKu : 1 + Real.pi ≤ (1 + Real.pi) * (N * ‖w‖) := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + Real.pi by linarith) (sub_nonneg.mpr hNw)]
  have hKt : N * ‖w‖ ≤ (1 + Real.pi) * (N * ‖w‖) := by
    nlinarith [mul_nonneg Real.pi_pos.le (mul_nonneg hN.le hw.le)]
  have hb := rpow_bound_by_base_and_inverse hq (hupper.trans hKu) (hlower.trans hKt) β
  rwa [Real.mul_rpow (by linarith : 0 ≤ 1 + Real.pi) (by linarith : 0 ≤ N * ‖w‖)] at hb

end CriticalFK.F02
