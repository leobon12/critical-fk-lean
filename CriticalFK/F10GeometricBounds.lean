import CriticalFK.F10SpectralAsymptotic
import Mathlib.Data.Nat.Choose.Bounds

/-! Bounds for polynomial factors multiplying geometric kernels. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.F10

theorem geometric_binomial_term_le_one {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (n k : ℕ) :
    (1 - r) ^ k * r ^ n * ((n + k).choose k : ℝ) ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun j => (1 - r) ^ j * r ^ (n + k - j) * ((n + k).choose j : ℝ))
    (s := Finset.range (n + k + 1))
    (fun j _ => by positivity)
    (show k ∈ Finset.range (n + k + 1) by simp)
  rw [← add_pow, sub_add_cancel, one_pow, Nat.add_sub_cancel] at h
  exact h

theorem geometric_polynomial_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (n k : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ k * r ^ n * (1 - r) ^ k ≤ k.factorial := by
  have hc : ((n + 1 : ℕ) : ℝ) ^ k ≤ (k.factorial : ℝ) * ((n + k).choose k : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) k (n + k)
    rw [show n + k + 1 - k = n + 1 by omega] at h
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    exact (div_le_iff₀ hf).mp h |>.trans_eq (mul_comm _ _)
  have hm := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ r ^ n * (1 - r) ^ k by positivity)
  have hb := mul_le_mul_of_nonneg_left (geometric_binomial_term_le_one hr hr1 n k)
    (show (0 : ℝ) ≤ k.factorial by positivity)
  nlinarith

theorem geometric_square_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (n : ℝ) ^ 2 * r ^ n ≤ 2 / (1 - r) ^ 2 := by
  have h := geometric_polynomial_bound hr hr1.le n 2
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, Nat.cast_add, mul_one] at h
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr1))).mpr
  have hm := mul_le_mul_of_nonneg_right
    (show (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (show 0 ≤ r ^ n * (1 - r) ^ 2 by positivity)
  nlinarith

theorem geometric_cube_pred_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 3 * r ^ (n - 1) ≤ 6 / (1 - r) ^ 3 := by
  have h := geometric_polynomial_bound hr hr1.le (n - 1) 3
  rw [Nat.sub_add_cancel hn] at h
  norm_num only [Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat, mul_one] at h
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr hr1) 3)).mpr h

end CriticalFK.F10
