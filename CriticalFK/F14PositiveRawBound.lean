import CriticalFK.F14PositiveRawSeries
import CriticalFK.F14KilledOperator

namespace CriticalFK.F14
open Real
open scoped ENNReal

lemma symmetric_quarter_tail_bound {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (F10.rawWeight (-(n : ℤ))).toReal * F10.symmetricBarrierKernel (-(1 / 4 : ℝ)) ((n : ℝ) / N) ≤
      (2 * (N : ℝ) ^ (-(1 / 4 : ℝ))) * rawQuarterTail N n := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hb := mul_le_mul_of_nonneg_left
    (symmetric_positive_quarter_bound (show (0 : ℝ) ≤ (n : ℝ) / N by positivity))
    (show 0 ≤ (F10.rawWeight (-(n : ℤ))).toReal from ENNReal.toReal_nonneg)
  by_cases hn : N ≤ n
  · have ht : 1 ≤ (n : ℝ) / N := (le_div_iff₀ hN0).mpr (by simpa using (show (N : ℝ) ≤ n by exact_mod_cast hn))
    rw [if_pos ht] at hb
    rw [rawQuarterTail, if_pos hn]
    apply hb.trans
    have hp := rpow_le_rpow (Nat.cast_nonneg (α := ℝ) n)
      (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [div_rpow (Nat.cast_nonneg n) hN0.le, rpow_neg hN0.le]
    have h := mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (F10.rawWeight (-(n : ℤ))).toReal * (2 / (N : ℝ) ^ (1 / 4 : ℝ)) by positivity)
    convert h using 1 <;> ring
  · have ht : ¬1 ≤ (n : ℝ) / N := by
      rw [not_le, div_lt_one hN0]
      exact_mod_cast (show n < N by omega)
    rw [if_neg ht, mul_zero] at hb
    simpa [rawQuarterTail, hn] using hb

lemma positive_raw_generator_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (n : ℝ) ^ 2 * (F10.rawWeight (-(n : ℤ))).toReal ≤ C * log ((n : ℝ) + 2))
    {N : ℕ} (hN : 0 < N) :
    (∑' z : ℤ, (F10.rawWeight z).toReal *
      (F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + z) - (N : ℝ) ^ (1 / 4 : ℝ))) ≤
      (N : ℝ) ^ (1 / 4 : ℝ) * ((128 * C + F10.rawDriftBound) * (log N + 1) / N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have h0 : (F10.rawWeight 0).toReal *
      (F10.realRecordBarrier (-(1 / 4 : ℝ)) ((N : ℤ) - 1 + 0) - (N : ℝ) ^ (1 / 4 : ℝ)) = 0 := by
    rw [add_zero, F10.realRecordBarrier_nat _ hN, neg_neg, sub_self, mul_zero]
  rw [F10.integer_tsum_pair (positive_barrier_generator_summable hN) h0]
  have hpair (n : ℕ) := F10.real_barrier_generator_pair (lambda := -(1 / 4 : ℝ)) hN n
  simp only [F10.realRecordBarrier_nat _ hN, neg_neg] at hpair
  simp_rw [hpair]
  have hmaj := (((rawQuarterTail_summable N).mul_left (2 * (N : ℝ) ^ (-(1 / 4 : ℝ)))).add
    (F10.rawDriftPair_norm_summable.div_const (N : ℝ))).mul_left ((N : ℝ) ^ (1 / 4 : ℝ))
  have hsum := (positive_barrier_generator_summable hN)
  have hsplus := hsum.comp_injective (Nat.cast_injective (R := ℤ))
  have hsminus := hsum.comp_injective (neg_injective.comp (Nat.cast_injective (R := ℤ)))
  have hspair : Summable (fun n : ℕ => (N : ℝ) ^ (1 / 4 : ℝ) *
      ((F10.rawWeight (-(n : ℤ))).toReal * F10.symmetricBarrierKernel (-(1 / 4 : ℝ)) ((n : ℝ) / N) +
        F10.asymmetricBarrierTerm (-(1 / 4 : ℝ)) N n)) := by
    exact (hsplus.add hsminus).congr hpair
  have hbound := hspair.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
    (add_le_add (symmetric_quarter_tail_bound hN n)
      ((le_abs_self _).trans (asymmetric_positive_quarter_bound hN n))) (rpow_nonneg hN0.le _)) hmaj
  simp only [tsum_mul_left] at hbound ⊢
  rw [Summable.tsum_add
    ((rawQuarterTail_summable N).mul_left (2 * (N : ℝ) ^ (-(1 / 4 : ℝ))))
    (F10.rawDriftPair_norm_summable.div_const (N : ℝ)), tsum_mul_left, tsum_div_const,
    rawQuarterTail_sum] at hbound
  apply hbound.trans
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hN0.le _)
  have ht := log_square_quarter_tail (fun n => (F10.rawWeight (-(n : ℤ))).toReal)
    (fun _ => ENNReal.toReal_nonneg) hC hb N hN
  have hd : (∑' n, |F10.rawDriftPair n|) ≤ F10.rawDriftBound := by
    unfold F10.rawDriftBound
    linarith
  calc
    _ ≤ 2 * (N : ℝ) ^ (-(1 / 4 : ℝ)) *
        (8 * C * (((4 / 3 : ℝ) * log N + 8) * (N : ℝ) ^ (-(3 / 4 : ℝ)))) +
        F10.rawDriftBound / N :=
      add_le_add (mul_le_mul_of_nonneg_left ht (by positivity))
        (div_le_div_of_nonneg_right hd hN0.le)
    _ = (16 * C * ((4 / 3 : ℝ) * log N + 8) + F10.rawDriftBound) / N := by
      have he : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ)⁻¹ := by
        rw [← rpow_add hN0]
        norm_num [rpow_neg_one]
      calc
        _ = 16 * C * ((4 / 3 : ℝ) * log N + 8) *
            ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (-(3 / 4 : ℝ))) + F10.rawDriftBound / N := by ring
        _ = _ := by rw [he]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hN0.le
      nlinarith [mul_nonneg hC hlog, mul_nonneg F10.rawDriftBound_pos.le hlog]

lemma positive_killed_raw_bound {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, (n : ℝ) ^ 2 * (F10.rawWeight (-(n : ℤ))).toReal ≤ C * log ((n : ℝ) + 2))
    (s : ℕ) :
    (∑' z : ℤ, F10.rawWeight z * killedNatTest (natPowerWeight (1 / 4 : ℝ)) ((s : ℤ) + z)) ≤
      ENNReal.ofReal (1 + (128 * C + F10.rawDriftBound) * (log ((s : ℝ) + 1) + 1) / ((s : ℝ) + 1)) *
        natPowerWeight (1 / 4 : ℝ) s := by
  have hN : 0 < s + 1 := by omega
  have hs : ((s + 1 : ℕ) : ℤ) - 1 = s := by push_cast; ring
  have hsum := positive_barrier_average_summable hN
  rw [hs] at hsum
  have he : (∑' z : ℤ, F10.rawWeight z * killedNatTest (natPowerWeight (1 / 4 : ℝ)) ((s : ℤ) + z)) =
      ENNReal.ofReal (∑' z : ℤ, (F10.rawWeight z).toReal * F10.realRecordBarrier (-(1 / 4 : ℝ)) ((s : ℤ) + z)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg ENNReal.toReal_nonneg
      (F10.realRecordBarrier_nonneg _ _)) hsum]
    apply tsum_congr
    intro z
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (F10.rawWeight_ne_top z),
      ← F10.recordBarrier_eq_ofReal, ← killedNatTest_inverse_power, neg_neg]
  rw [he, natPowerWeight, ← ENNReal.ofReal_mul (by
    have := F10.rawDriftBound_pos
    have := log_nonneg (show 1 ≤ (s : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) s])
    positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := positive_raw_generator_bound hC hb hN
  rw [positive_barrier_generator_eq hN, hs] at h
  push_cast at h
  nlinarith

end CriticalFK.F14
