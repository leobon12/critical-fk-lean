import CriticalFK.F10RawRealLaw
import CriticalFK.F10AsymmetricGenerator
import CriticalFK.F10BarrierLimit

/-! Exact pairing of positive and negative jumps in the killed generator. -/
noncomputable section
open scoped BigOperators
namespace CriticalFK.F10

theorem realRecordBarrier_nat (lambda : ℝ) {N : ℕ} (hN : 0 < N) :
    realRecordBarrier lambda ((N : ℤ) - 1) = (N : ℝ) ^ (-lambda) := by
  rw [realRecordBarrier, if_pos (by omega)]
  congr 1
  push_cast
  ring

theorem realRecordBarrier_nat_add (lambda : ℝ) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    realRecordBarrier lambda ((N : ℤ) - 1 + n) =
      (N : ℝ) ^ (-lambda) * (1 + (n : ℝ) / N) ^ (-lambda) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [realRecordBarrier, if_pos (by omega), ← Real.mul_rpow hn.le (by positivity)]
  congr 1
  push_cast
  field_simp
  ring

theorem realRecordBarrier_nat_sub (lambda : ℝ) {N : ℕ} (hN : 0 < N) (n : ℕ) :
    realRecordBarrier lambda ((N : ℤ) - 1 - n) =
      (N : ℝ) ^ (-lambda) *
        (if (n : ℝ) / N < 1 then (1 - (n : ℝ) / N) ^ (-lambda) else 0) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have heq : (n : ℝ) / N < 1 ↔ n < N := by
    rw [div_lt_one hn]
    exact_mod_cast Iff.rfl
  by_cases h : n < N
  · rw [if_pos (heq.mpr h), realRecordBarrier, if_pos (by omega),
      ← Real.mul_rpow hn.le (by have := heq.mpr h; linarith)]
    congr 1
    push_cast
    field_simp
    ring
  · rw [if_neg (heq.not.mpr h), mul_zero, realRecordBarrier, if_neg (by omega)]

theorem real_barrier_generator_pair {lambda : ℝ} {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (rawWeight (n : ℤ)).toReal *
        (realRecordBarrier lambda ((N : ℤ) - 1 + n) - realRecordBarrier lambda ((N : ℤ) - 1)) +
      (rawWeight (-(n : ℤ))).toReal *
        (realRecordBarrier lambda ((N : ℤ) - 1 + -n) - realRecordBarrier lambda ((N : ℤ) - 1)) =
      (N : ℝ) ^ (-lambda) *
        ((rawWeight (-(n : ℤ))).toReal * symmetricBarrierKernel lambda ((n : ℝ) / N) +
          asymmetricBarrierTerm lambda N n) := by
  rw [realRecordBarrier_nat_add lambda hN, realRecordBarrier_nat lambda hN,
    ← sub_eq_add_neg, realRecordBarrier_nat_sub lambda hN]
  unfold symmetricBarrierKernel asymmetricBarrierTerm
  ring

theorem real_barrier_generator_paired {lambda : ℝ} (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    (∑' z : ℤ, (rawWeight z).toReal *
      (realRecordBarrier lambda ((N : ℤ) - 1 + z) - realRecordBarrier lambda ((N : ℤ) - 1))) =
      (N : ℝ) ^ (-lambda) *
        ((∑' n : ℕ, (rawWeight (-(n : ℤ))).toReal * symmetricBarrierKernel lambda ((n : ℝ) / N)) +
          ∑' n : ℕ, asymmetricBarrierTerm lambda N n) := by
  rw [integer_tsum_pair (real_barrier_generator_summable hl _) (by simp)]
  simp_rw [real_barrier_generator_pair hN]
  rw [tsum_mul_left, Summable.tsum_add
    (symmetricBarrierKernel_summable _ rawWeight_negative_summable lambda hl N)
    (asymmetricBarrierTerm_summable hl hl1 N)]

end CriticalFK.F10
