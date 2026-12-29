import CriticalFK.F14PositiveTail
import CriticalFK.F14PositiveKernel

namespace CriticalFK.F14
open Real

lemma raw_positive_quarter_summable :
    Summable (fun n : ℕ => (F10.rawWeight (n : ℤ)).toReal * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := F10.rawWeight_logarithmic_envelope
  exact log_square_quarter_summable _ (fun _ => ENNReal.toReal_nonneg) hC.le (fun n => (hb n).1)

lemma raw_negative_quarter_summable :
    Summable (fun n : ℕ => (F10.rawWeight (-(n : ℤ))).toReal * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := F10.rawWeight_logarithmic_envelope
  exact log_square_quarter_summable _ (fun _ => ENNReal.toReal_nonneg) hC.le (fun n => (hb n).2)

lemma positive_barrier_average_summable {N : ℕ} (hN : 0 < N) :
    Summable (fun z : ℤ => (F10.rawWeight z).toReal *
      F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + z)) := by
  apply Summable.of_nat_of_neg
  · apply Summable.of_nonneg_of_le (fun n => mul_nonneg ENNReal.toReal_nonneg
      (F10.realRecordBarrier_nonneg _ _)) _ (raw_positive_quarter_summable.mul_left ((N : ℝ) ^ (1 / 4 : ℝ)))
    intro n
    rw [F10.realRecordBarrier_nat_add _ hN, neg_neg]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hd := div_le_self (Nat.cast_nonneg (α := ℝ) n) hN1
    have hp := rpow_le_rpow (show (0 : ℝ) ≤ 1 + (n : ℝ) / N by positivity)
      (show 1 + (n : ℝ) / N ≤ (n : ℝ) + 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    calc
      _ ≤ (F10.rawWeight (n : ℤ)).toReal * ((N : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) + 1) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (rpow_nonneg (by positivity) _)) ENNReal.toReal_nonneg
      _ = _ := by ring
  · apply Summable.of_nonneg_of_le (fun n => mul_nonneg ENNReal.toReal_nonneg
      (F10.realRecordBarrier_nonneg _ _)) _
      (F10.rawWeight_negative_summable.mul_right (F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1)))
    intro n
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact positive_barrier_monotone (by norm_num : (0 : ℝ) ≤ 1 / 4) (by omega)

lemma positive_barrier_generator_summable {N : ℕ} (hN : 0 < N) :
    Summable (fun z : ℤ => (F10.rawWeight z).toReal *
      (F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + z) - (N : ℝ) ^ (1 / 4 : ℝ))) := by
  simpa only [mul_sub] using (positive_barrier_average_summable hN).sub
    (F10.rawWeight_real_summable.mul_right ((N : ℝ) ^ (1 / 4 : ℝ)))

lemma positive_barrier_generator_eq {N : ℕ} (hN : 0 < N) :
    (∑' z : ℤ, (F10.rawWeight z).toReal *
      (F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + z) - (N : ℝ) ^ (1 / 4 : ℝ))) =
      (∑' z : ℤ, (F10.rawWeight z).toReal *
        F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + z)) - (N : ℝ) ^ (1 / 4 : ℝ) := by
  simp only [mul_sub]
  rw [Summable.tsum_sub (positive_barrier_average_summable hN)
    (F10.rawWeight_real_summable.mul_right _), tsum_mul_right, F10.rawWeight_real_sum, one_mul]

noncomputable def rawQuarterTail (N n : ℕ) : ℝ :=
  if N ≤ n then (F10.rawWeight (-(n : ℤ))).toReal * ((n : ℝ) + 1) ^ (1 / 4 : ℝ) else 0

lemma rawQuarterTail_nonneg (N n : ℕ) : 0 ≤ rawQuarterTail N n := by
  unfold rawQuarterTail
  split_ifs <;> positivity

lemma rawQuarterTail_summable (N : ℕ) : Summable (rawQuarterTail N) := by
  apply Summable.of_nonneg_of_le (rawQuarterTail_nonneg N) _ raw_negative_quarter_summable
  intro n
  unfold rawQuarterTail
  split_ifs
  · exact le_rfl
  · positivity

lemma rawQuarterTail_sum (N : ℕ) : (∑' n, rawQuarterTail N n) =
    ∑' k, (F10.rawWeight (-((k + N : ℕ) : ℤ))).toReal *
      ((k + N : ℕ) + 1 : ℝ) ^ (1 / 4 : ℝ) := by
  have h := (rawQuarterTail_summable N).sum_add_tsum_nat_add N
  have hz : (∑ n ∈ Finset.range N, rawQuarterTail N n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp only [rawQuarterTail, if_neg (show ¬N ≤ n by have := Finset.mem_range.mp hn; omega)]
  rw [hz, zero_add] at h
  rw [← h]
  apply tsum_congr
  intro n
  simp [rawQuarterTail]

end CriticalFK.F14
