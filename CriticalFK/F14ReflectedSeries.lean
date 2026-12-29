import CriticalFK.F14ReflectedBounds
import Mathlib.Analysis.PSeries

namespace CriticalFK.F14
open Real Set Filter
open scoped Topology

lemma log_add_two_quarter_bound {t : ℝ} (ht : 1 ≤ t) :
    log (t + 2) ≤ (log 3 + 4) * t ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp : 1 ≤ t ^ (1 / 4 : ℝ) := one_le_rpow ht (by norm_num)
  have hlog := log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  calc
    _ ≤ log (3 * t) := log_le_log (by positivity) (by linarith)
    _ = log 3 + log t := log_mul (by norm_num) ht0.ne'
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp hlog3]

lemma log_square_envelope_log_summable (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2)) :
    Summable (fun n : ℕ => f n * log (n + 2)) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) :=
    summable_nat_rpow.mpr (by norm_num)
  apply (hs.mul_left (C * (log 3 + 4) ^ 2)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith)
  have hlog := log_add_two_quarter_bound hn1
  have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hf' : f n ≤ C * log ((n : ℝ) + 2) / (n : ℝ) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hn0)).mpr (by simpa [mul_comm] using henv n)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf _) hl)]
  calc
    _ ≤ (C * log ((n : ℝ) + 2) / (n : ℝ) ^ 2) * log ((n : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right hf' hl
    _ ≤ C * ((log 3 + 4) * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [show (C * log ((n : ℝ) + 2) / (n : ℝ) ^ 2) * log ((n : ℝ) + 2) =
        C * log ((n : ℝ) + 2) ^ 2 / (n : ℝ) ^ 2 by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hl hlog 2) hC) (sq_nonneg _)
    _ = C * (log 3 + 4) ^ 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [mul_pow, show C * ((log 3 + 4) ^ 2 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2) / (n : ℝ) ^ 2 =
        C * (log 3 + 4) ^ 2 * (((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 / (n : ℝ) ^ 2) by ring,
        ← rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2, ← rpow_mul hn0.le,
        ← rpow_natCast (n : ℝ) 2, ← rpow_sub hn0]
      norm_num

lemma reflectedLog_series_summable (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2)) (N : ℕ) :
    Summable (fun n : ℕ => f n * reflectedLog ((n : ℝ) / N)) := by
  by_cases hN : N = 0
  · subst N
    simp [reflectedLog_zero]
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  have hs := (log_square_envelope_log_summable f hf hC henv).mul_right 2
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (2 * N)] with n hnn
  have hnnr : 2 * (N : ℝ) ≤ n := by exact_mod_cast hnn
  have hfar := reflectedLog_far_bound ((le_div_iff₀ hn).mpr hnnr)
  have hdiv : (n : ℝ) / N ≤ n := div_le_self (Nat.cast_nonneg n) hn1
  have hlog := log_le_log (by positivity : 0 < (n : ℝ) / N + 1)
    (show (n : ℝ) / N + 1 ≤ (n : ℝ) + 2 by linarith)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hf n)]
  calc
    _ ≤ f n * (2 * log ((n : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (hfar.trans (by linarith)) (hf n)
    _ = _ := by ring

end CriticalFK.F14
