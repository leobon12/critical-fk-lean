import CriticalFK.F14PositiveOperator

namespace CriticalFK.F14
open Real
open scoped ENNReal

lemma shifted_ratio_power_bound {x y θ : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (x / y) ^ θ ≤ 2 * ((x + 1) / (y + 1)) ^ θ := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hr : x / y ≤ 2 * ((x + 1) / (y + 1)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hy0 (by positivity)]
    nlinarith
  calc
    _ ≤ (2 * ((x + 1) / (y + 1))) ^ θ := rpow_le_rpow (by positivity) hr hθ
    _ = (2 : ℝ) ^ θ * ((x + 1) / (y + 1)) ^ θ := mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (by positivity) _)
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hθ1

lemma exp_abs_log_le_power_pair {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) :
    exp (θ * |log (x / y)|) ≤ (x / y) ^ θ + (y / x) ^ θ := by
  have hr : 0 < x / y := by positivity
  have hi : log (y / x) = - log (x / y) := by
    rw [log_div hy.ne' hx.ne', log_div hx.ne' hy.ne']
    ring
  by_cases hl : 0 ≤ log (x / y)
  · rw [abs_of_nonneg hl, rpow_def_of_pos hr, mul_comm θ]
    exact le_add_of_nonneg_right (rpow_nonneg (by positivity) _)
  · rw [abs_of_neg (lt_of_not_ge hl), rpow_def_of_pos (show 0 < y / x by positivity), hi,
      mul_comm θ]
    exact le_add_of_nonneg_left (rpow_nonneg hr.le _)

lemma regularized_power_pair (p q : ℕ) (hp : 0 < p) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    exp (θ * |log ((q : ℝ) / p)|) ≤
      2 * ((((q : ℝ) + 1) ^ θ / ((p : ℝ) + 1) ^ θ) +
        (((q : ℝ) + 1) ^ (-θ) / ((p : ℝ) + 1) ^ (-θ))) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by positivity
  have he : ((q : ℝ) + 1) ^ (-θ) / ((p : ℝ) + 1) ^ (-θ) =
      (((p : ℝ) + 1) / ((q : ℝ) + 1)) ^ θ := by
    rw [rpow_neg (by positivity), rpow_neg (by positivity), div_rpow (by positivity) (by positivity)]
    simp [div_eq_mul_inv, mul_comm]
  rw [he, ← div_rpow (by positivity) (by positivity)]
  by_cases hq : q = 0
  · subst q
    simp only [Nat.cast_zero, zero_div, log_zero, abs_zero, mul_zero, exp_zero, zero_add,
      div_one]
    have h := one_le_rpow (show 1 ≤ (p : ℝ) + 1 by linarith) hθ
    nlinarith [rpow_nonneg (show 0 ≤ 1 / ((p : ℝ) + 1) by positivity) θ]
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hq0 : (0 : ℝ) < q := by positivity
    apply (exp_abs_log_le_power_pair hq0 hp0).trans
    have h := add_le_add (shifted_ratio_power_bound hq1 hp1 hθ hθ1)
      (shifted_ratio_power_bound hp1 hq1 hθ hθ1)
    nlinarith

lemma natPowerWeight_pos (θ : ℝ) (q : ℕ) : 0 < natPowerWeight θ q := by
  exact ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (by positivity) _)

lemma regularized_power_pair_ennreal (p q : ℕ) (hp : 0 < p) {θ : ℝ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal (exp (θ * |log ((q : ℝ) / p)|)) ≤
      2 * (natPowerWeight θ q / natPowerWeight θ p +
        natPowerWeight (-θ) q / natPowerWeight (-θ) p) := by
  have h := ENNReal.ofReal_le_ofReal (regularized_power_pair p q hp hθ hθ1)
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (by positivity : 0 ≤ ((q : ℝ) + 1) ^ θ / ((p : ℝ) + 1) ^ θ)
      (by positivity : 0 ≤ ((q : ℝ) + 1) ^ (-θ) / ((p : ℝ) + 1) ^ (-θ)),
    ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (show 0 < (p : ℝ) + 1 by positivity) θ),
    ENNReal.ofReal_div_of_pos (rpow_pos_of_pos (show 0 < (p : ℝ) + 1 by positivity) (-θ)),
    natPowerWeight] using h

lemma pointed_power_ratio_bound {p : ℕ} {θ : ℝ} {C : ℝ≥0∞}
    (h : (∑' q, pointedSpineKernel p q * natPowerWeight θ q) ≤ C * natPowerWeight θ p) :
    (∑' q, pointedSpineKernel p q * (natPowerWeight θ q / natPowerWeight θ p)) ≤ C := by
  simp only [div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right]
  apply (mul_le_mul_of_nonneg_right h zero_le).trans_eq
  rw [mul_assoc, ENNReal.mul_inv_cancel (natPowerWeight_pos θ p).ne' (natPowerWeight_finite θ p), mul_one]

end CriticalFK.F14
