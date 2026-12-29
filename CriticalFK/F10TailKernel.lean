import CriticalFK.F10GeometricBounds
import CriticalFK.F10RawSpectral

/-! Cancellation between the geometric kernels of the two increment tails. -/
noncomputable section
open Set
namespace CriticalFK.F10

theorem rational_power_difference {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b)
    (htb : t - 1 ≤ b) (n : ℕ) :
    |(1 / (1 + t)) ^ (n + 4) - (1 - t) ^ n| ≤
      t ^ 2 * n * (1 / (1 + t)) ^ (n - 1) +
        4 * t * (1 / (1 + t)) ^ n + b ^ n := by
  let r := 1 / (1 + t)
  let x := max (1 - t) 0
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hx : 0 ≤ x := le_max_right _ _
  have hxr : x ≤ r := by
    apply max_le _ hr
    apply (le_div_iff₀ (by positivity : 0 < 1 + t)).mpr
    nlinarith [sq_nonneg t]
  have hdiff : |r - x| ≤ t ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hxr)]
    dsimp [r, x]
    have hbase : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
      field_simp
      ring
    calc
      _ ≤ 1 / (1 + t) - (1 - t) := sub_le_sub_left (le_max_left _ _) _
      _ = t ^ 2 / (1 + t) := hbase
      _ ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
  have hpow : |r ^ n - x ^ n| ≤ t ^ 2 * n * r ^ (n - 1) := by
    have h := abs_pow_sub_pow_le r x n
    rw [abs_of_nonneg hr, abs_of_nonneg hx, max_eq_left hxr] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdiff (by positivity)) (pow_nonneg hr _))
  have hfour : |r ^ 4 - 1| ≤ 4 * t := by
    have h := abs_pow_sub_pow_le r (1 : ℝ) 4
    have hrt : |r - 1| ≤ t := by
      rw [abs_of_nonpos (by linarith)]
      dsimp [r]
      calc
        _ = t / (1 + t) := by field_simp; ring
        _ ≤ t := div_le_self ht.le (by linarith)
    norm_num [abs_of_nonneg hr, max_eq_right hr1] at h
    linarith
  have hnegative : |x ^ n - (1 - t) ^ n| ≤ b ^ n := by
    by_cases ht1 : t ≤ 1
    · simp only [x, max_eq_left (by linarith : 0 ≤ 1 - t), sub_self, abs_zero]
      positivity
    · cases n with
      | zero => simp
      | succ n =>
        have hx0 : x = 0 := max_eq_right (by linarith)
        rw [hx0, zero_pow (by omega), zero_sub, abs_neg, abs_pow,
          abs_of_nonpos (by linarith)]
        exact pow_le_pow_left₀ (by linarith) (by linarith) _
  calc
    _ ≤ |r ^ (n + 4) - r ^ n| + |r ^ n - x ^ n| +
        |x ^ n - (1 - t) ^ n| := by
      dsimp only [r]
      exact (abs_sub_le _ (x ^ n) _).trans
        (add_le_add (abs_sub_le _ _ _) (le_refl _))
    _ ≤ 4 * t * r ^ n + t ^ 2 * n * r ^ (n - 1) + b ^ n := by
      apply add_le_add (add_le_add ?_ hpow) hnegative
      rw [pow_add, ← mul_sub_one, abs_mul, abs_of_nonneg (pow_nonneg hr _)]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hfour (pow_nonneg hr n)
    _ = _ := by dsimp [r]; ring

theorem rational_difference_scaled_bound {t b : ℝ} (ht : 0 < t) (ht2 : t ≤ 2)
    (hb : 0 ≤ b) (hb1 : b < 1) (htb : t - 1 ≤ b) (n : ℕ) :
    (n : ℝ) ^ 2 * |(1 / (1 + t)) ^ (n + 4) - (1 - t) ^ n| ≤
      234 / t + 2 / (1 - b) ^ 2 := by
  let r := 1 / (1 + t)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have he : 1 - r = t / (1 + t) := by dsimp [r]; field_simp; ring
  have htwo : (n : ℝ) ^ 2 * (4 * t * r ^ n) ≤ 72 / t := by
    have h := mul_le_mul_of_nonneg_left (geometric_square_bound hr hr1 n)
      (show 0 ≤ 4 * t by positivity)
    have hid : 4 * t * (2 / (1 - r) ^ 2) = 8 * (1 + t) ^ 2 / t := by
      rw [he]
      field_simp
      ring
    rw [hid] at h
    have hpoly : 8 * (1 + t) ^ 2 ≤ 72 := by nlinarith
    calc
      _ = 4 * t * ((n : ℝ) ^ 2 * r ^ n) := by ring
      _ ≤ 8 * (1 + t) ^ 2 / t := h
      _ ≤ _ := div_le_div_of_nonneg_right hpoly ht.le
  have hthree : (n : ℝ) ^ 2 * (t ^ 2 * n * r ^ (n - 1)) ≤ 162 / t := by
    by_cases hn : n = 0
    · simp only [hn, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      positivity
    have h := mul_le_mul_of_nonneg_left (geometric_cube_pred_bound hr hr1 (by omega : 1 ≤ n))
      (sq_nonneg t)
    have hid : t ^ 2 * (6 / (1 - r) ^ 3) = 6 * (1 + t) ^ 3 / t := by
      rw [he]
      field_simp
    rw [hid] at h
    have hpoly : 6 * (1 + t) ^ 3 ≤ 162 := by
      have := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + t) (by linarith : 1 + t ≤ 3) 3
      norm_num at this
      linarith
    calc
      _ = t ^ 2 * ((n : ℝ) ^ 3 * r ^ (n - 1)) := by ring
      _ ≤ 6 * (1 + t) ^ 3 / t := h
      _ ≤ _ := div_le_div_of_nonneg_right hpoly ht.le
  have h := mul_le_mul_of_nonneg_left (rational_power_difference ht hb htb n)
    (sq_nonneg (n : ℝ))
  have hbnd := geometric_square_bound hb hb1 n
  change (n : ℝ) ^ 2 * |r ^ (n + 4) - (1 - t) ^ n| ≤
    (n : ℝ) ^ 2 * (t ^ 2 * n * r ^ (n - 1) + 4 * t * r ^ n + b ^ n) at h
  change (n : ℝ) ^ 2 * |r ^ (n + 4) - (1 - t) ^ n| ≤ _
  calc
    _ ≤ (n : ℝ) ^ 2 * (t ^ 2 * n * r ^ (n - 1) + 4 * t * r ^ n + b ^ n) := h
    _ = (n : ℝ) ^ 2 * (t ^ 2 * n * r ^ (n - 1)) +
        (n : ℝ) ^ 2 * (4 * t * r ^ n) + (n : ℝ) ^ 2 * b ^ n := by ring
    _ ≤ 162 / t + 72 / t + 2 / (1 - b) ^ 2 := add_le_add (add_le_add hthree htwo) hbnd
    _ = _ := by ring

end CriticalFK.F10
