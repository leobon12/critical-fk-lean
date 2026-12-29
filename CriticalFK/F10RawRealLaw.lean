import CriticalFK.F10Normalization
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real-valued forms of the normalized jump law and killed barrier. -/
noncomputable section
open scoped BigOperators ENNReal
namespace CriticalFK.F10

theorem rawWeight_ne_top (z : ℤ) : rawWeight z ≠ ⊤ :=
  ENNReal.ne_top_of_tsum_ne_top (by rw [rawWeight_sum]; norm_num) z

theorem rawWeight_real_summable : Summable (fun z : ℤ => (rawWeight z).toReal) :=
  ENNReal.summable_toReal (by rw [rawWeight_sum]; norm_num)

theorem rawWeight_real_sum : (∑' z : ℤ, (rawWeight z).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq rawWeight_ne_top, rawWeight_sum, ENNReal.toReal_one]

theorem rawWeight_positive_summable : Summable (fun n : ℕ => (rawWeight (n : ℤ)).toReal) :=
  rawWeight_real_summable.comp_injective Nat.cast_injective

theorem rawWeight_negative_summable : Summable (fun n : ℕ => (rawWeight (-(n : ℤ))).toReal) :=
  rawWeight_real_summable.comp_injective (neg_injective.comp Nat.cast_injective)

def realRecordBarrier (lambda : ℝ) (s : ℤ) : ℝ :=
  if 0 ≤ s then (1 + (s : ℝ)) ^ (-lambda) else 0

theorem realRecordBarrier_nonneg (lambda : ℝ) (s : ℤ) : 0 ≤ realRecordBarrier lambda s := by
  unfold realRecordBarrier
  split_ifs with h
  · exact Real.rpow_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ 1 + s by omega)) _
  · rfl

theorem realRecordBarrier_le_one {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    realRecordBarrier lambda s ≤ 1 := by
  unfold realRecordBarrier
  split_ifs with h
  · apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr hl)
    exact_mod_cast (show (1 : ℤ) ≤ 1 + s by omega)
  · norm_num

theorem recordBarrier_eq_ofReal (lambda : ℝ) (s : ℤ) :
    recordBarrier lambda s = ENNReal.ofReal (realRecordBarrier lambda s) := by
  unfold recordBarrier realRecordBarrier
  split_ifs <;> simp

theorem recordBarrier_ne_top (lambda : ℝ) (s : ℤ) : recordBarrier lambda s ≠ ⊤ := by
  rw [recordBarrier_eq_ofReal]
  exact ENNReal.ofReal_ne_top

theorem recordBarrier_toReal (lambda : ℝ) (s : ℤ) :
    (recordBarrier lambda s).toReal = realRecordBarrier lambda s := by
  rw [recordBarrier_eq_ofReal, ENNReal.toReal_ofReal (realRecordBarrier_nonneg _ _)]

theorem recordBarrier_le_one {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    recordBarrier lambda s ≤ 1 := by
  rw [recordBarrier_eq_ofReal, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (realRecordBarrier_le_one hl s)

theorem barrier_average_le_one {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≤ 1 := by
  rw [← rawWeight_sum]
  exact ENNReal.tsum_le_tsum (fun z => mul_le_of_le_one_right' (recordBarrier_le_one hl _))

theorem real_barrier_average_summable {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    Summable (fun z : ℤ => (rawWeight z).toReal * realRecordBarrier lambda (s + z)) := by
  apply Summable.of_nonneg_of_le
    (fun z => mul_nonneg ENNReal.toReal_nonneg (realRecordBarrier_nonneg _ _))
    (fun z => mul_le_of_le_one_right ENNReal.toReal_nonneg (realRecordBarrier_le_one hl _))
    rawWeight_real_summable

theorem real_barrier_generator_summable {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    Summable (fun z : ℤ => (rawWeight z).toReal *
      (realRecordBarrier lambda (s + z) - realRecordBarrier lambda s)) := by
  simpa only [mul_sub] using (real_barrier_average_summable hl s).sub
    (rawWeight_real_summable.mul_right (realRecordBarrier lambda s))

theorem real_barrier_generator_eq {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ) :
    (∑' z : ℤ, (rawWeight z).toReal *
      (realRecordBarrier lambda (s + z) - realRecordBarrier lambda s)) =
      (∑' z : ℤ, (rawWeight z).toReal * realRecordBarrier lambda (s + z)) -
        realRecordBarrier lambda s := by
  simp only [mul_sub]
  rw [Summable.tsum_sub (real_barrier_average_summable hl s)
    (rawWeight_real_summable.mul_right _), tsum_mul_right, rawWeight_real_sum, one_mul]

theorem integer_tsum_pair {g : ℤ → ℝ} (hg : Summable g) (h0 : g 0 = 0) :
    (∑' z : ℤ, g z) = ∑' n : ℕ, (g n + g (-n)) := by
  have hp := hg.comp_injective (Nat.cast_injective (R := ℤ))
  have hm := hg.comp_injective (neg_injective.comp (Nat.cast_injective (R := ℤ)))
  rw [hp.tsum_of_nat_of_neg hm, h0, sub_zero]
  exact (hp.tsum_add hm).symm

theorem barrier_superharmonic_of_real_generator {lambda : ℝ} (hl : 0 ≤ lambda) (s : ℤ)
    (h : (∑' z : ℤ, (rawWeight z).toReal *
      (realRecordBarrier lambda (s + z) - realRecordBarrier lambda s)) ≤ 0) :
    (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≤ recordBarrier lambda s := by
  have hfinite : (∑' z : ℤ, rawWeight z * recordBarrier lambda (s + z)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (barrier_average_le_one hl s)
  apply (ENNReal.toReal_le_toReal hfinite (recordBarrier_ne_top _ _)).mp
  rw [ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top (rawWeight_ne_top z)
    (recordBarrier_ne_top _ _)), recordBarrier_toReal]
  simp only [ENNReal.toReal_mul, recordBarrier_toReal]
  rw [real_barrier_generator_eq hl s] at h
  linarith

end CriticalFK.F10
