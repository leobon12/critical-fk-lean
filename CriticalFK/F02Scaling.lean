import CriticalFK.F02LogBounds

/-! The local function scale and the coefficient scale differ by the
Jacobian factor `1/n` of the shrinking Hankel contour. -/

noncomputable section

open Complex

namespace CriticalFK.F02

def singularityScale (α β N : ℝ) : ℝ := N ^ (-α) * (Real.log N) ^ β

theorem singularityScale_pos (α β : ℝ) {N : ℝ} (hN : 1 < N) :
    0 < singularityScale α β N :=
  mul_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hN) _)
    (Real.rpow_pos_of_pos (Real.log_pos hN) _)

theorem coefficientScale_eq_singularityScale_div (α β : ℝ) {n : ℕ} (hn : 0 < n) :
    coefficientScale α β n = singularityScale α β n / n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [coefficientScale, singularityScale, Real.rpow_sub hn', Real.rpow_one]
  ring

theorem norm_singularModel (α β : ℝ) (z : ℂ) :
    ‖singularModel α β z‖ = ‖1 - z‖ ^ α * ‖log (1 - z)‖ ^ β := by
  simp only [singularModel, norm_mul, norm_cpow_real, norm_neg]

theorem normalized_model_bound (α β : ℝ) {N : ℝ} {z : ℂ}
    (hN : 0 < N) (hz : 0 < ‖1 - z‖) (hNz : 1 ≤ N * ‖1 - z‖)
    (hz' : ‖1 - z‖ ≤ Real.exp (-1)) :
    ‖singularModel α β z‖ / singularityScale α β N ≤
      (1 + Real.pi) ^ |β| * (N * ‖1 - z‖) ^ (|α| + |β|) := by
  obtain ⟨hl, hlN, hlT⟩ := logarithmic_radius_bounds hN hz hNz hz'
  have hL : 0 < Real.log N := by linarith
  have hlog : 0 < ‖log (1 - z)‖ := by
    have := (norm_log_bounds hz hz').1
    linarith
  have he : ‖singularModel α β z‖ / singularityScale α β N =
      (N * ‖1 - z‖) ^ α * (‖log (1 - z)‖ / Real.log N) ^ β := by
    rw [norm_singularModel, singularityScale, Real.div_rpow (norm_nonneg _) hL.le,
      Real.mul_rpow hN.le hz.le, Real.rpow_neg hN.le]
    field_simp
  rw [he]
  have hpow := Real.rpow_le_rpow_of_exponent_le hNz (le_abs_self α)
  have hbound := normalized_log_power_bound hN hz hNz hz' β
  calc
    _ ≤ (N * ‖1 - z‖) ^ |α| * ((1 + Real.pi) ^ |β| * (N * ‖1 - z‖) ^ |β|) :=
      mul_le_mul hpow hbound (Real.rpow_nonneg (le_of_lt (div_pos hlog hL)) _)
        (Real.rpow_nonneg (mul_nonneg hN.le hz.le) _)
    _ = _ := by rw [Real.rpow_add (mul_pos hN hz)]; ring

end CriticalFK.F02
