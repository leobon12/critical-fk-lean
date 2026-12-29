import CriticalFK.F14ReflectedRaw
import CriticalFK.F10RawRealLaw

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma log_positive_series_summable (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2)) (N : ℕ) :
    Summable (fun n : ℕ => f n * log (1 + (n : ℝ) / N)) := by
  by_cases hN : N = 0
  · subst N; simp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hf n)
    (log_nonneg (le_add_of_nonneg_right (by positivity)))) _
    (log_square_envelope_log_summable f hf hC henv)
  intro n
  apply mul_le_mul_of_nonneg_left _ (hf n)
  apply log_le_log (by positivity)
  have hd := div_le_self (Nat.cast_nonneg (α := ℝ) n) hN1
  linarith

lemma log_negative_series_summable (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2)) (N : ℕ) :
    Summable (fun n : ℕ => f n * log (1 - (n : ℝ) / N)) := by
  have hs := (reflectedLog_series_summable f hf hC henv N).sub
    (log_positive_series_summable f hf hC henv N)
  convert! hs using 1
  funext n
  unfold reflectedLog
  ring

lemma raw_log_series_summable (N : ℕ) :
    Summable (fun z : ℤ => (F10.rawWeight z).toReal * log (1 + (z : ℝ) / N)) := by
  obtain ⟨C, hC, hb⟩ := F10.rawWeight_logarithmic_envelope
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast] using log_positive_series_summable
      (fun n => (F10.rawWeight (n : ℤ)).toReal) (fun _ => ENNReal.toReal_nonneg)
      hC.le (fun n => (hb n).1) N
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_div, ← sub_eq_add_neg] using
      log_negative_series_summable (fun n => (F10.rawWeight (-(n : ℤ))).toReal)
        (fun _ => ENNReal.toReal_nonneg) hC.le (fun n => (hb n).2) N

lemma raw_integer_log_generator_limit :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) *
      ∑' z : ℤ, (F10.rawWeight z).toReal * log (1 + (z : ℝ) / N))
      atTop (𝓝 0) := by
  apply raw_reflected_log_generator_limit.congr
  intro N
  congr 1
  rw [F10.integer_tsum_pair (raw_log_series_summable N) (by simp)]
  simp only [Int.cast_natCast, Int.cast_neg, neg_div, ← sub_eq_add_neg]

end CriticalFK.F14
