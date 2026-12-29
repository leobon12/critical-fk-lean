import CriticalFK.F14PointedReflection
import CriticalFK.F14NBLog
import CriticalFK.F14ShiftedRawLog
import CriticalFK.F14TsumSplit

namespace CriticalFK.F14
open Real
open scoped ENNReal

noncomputable def natLogWeight (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal (log ((q : ℝ) + 1))

lemma nbLogMean_ennreal (k : ℕ) :
    (∑' j, (F10.nbKernel k j : ℝ≥0∞) * natLogWeight j) = ENNReal.ofReal (nbLogMean k) := by
  unfold nbLogMean
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (NNReal.coe_nonneg _)
    (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith))) (nbLogMean_summable k)]
  apply tsum_congr
  intro j
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  simp only [ENNReal.ofReal_coe_nnreal, natLogWeight]

lemma log_operator_face (n k : ℕ) :
    ENNReal.ofReal (log ((n : ℝ) + 2 + (((k : ℤ) - 1 : ℤ) : ℝ))) = natLogWeight (n + k) := by
  simp only [natLogWeight, Int.cast_sub, Int.cast_natCast, Int.cast_one, Nat.cast_add]
  congr 2
  ring

lemma log_operator_head (n : ℕ) :
    (∑ j ∈ Finset.range n, normalizedPartition j *
      ENNReal.ofReal (log ((n : ℝ) + 2 + ((-(j : ℤ) - 2 : ℤ) : ℝ)))) =
      ∑ j ∈ Finset.range n, normalizedPartition j * natLogWeight (n - j - 1) := by
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  congr 1
  simp only [natLogWeight, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ n - j), Nat.cast_sub (by omega : j ≤ n), Nat.cast_one]
  congr 2
  ring

lemma log_operator_tail (n k : ℕ) :
    normalizedPartition (k + n) *
      ENNReal.ofReal (log ((n : ℝ) + 2 + ((-((k + n : ℕ) : ℤ) - 2 : ℤ) : ℝ))) =
      normalizedPartition (n + k) * ENNReal.ofReal (log (k : ℝ)) := by
  rw [Nat.add_comm k n]
  congr 1
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Nat.cast_add]
  rw [show (n : ℝ) + 2 + (-((n : ℝ) + k) - 2) = -(k : ℝ) by ring, log_neg_eq_log]

lemma log_operator_negative_split (n : ℕ) :
    (∑' j : ℕ, normalizedPartition j *
      ENNReal.ofReal (log ((n : ℝ) + 2 + ((-(j : ℤ) - 2 : ℤ) : ℝ)))) =
    (∑ j ∈ Finset.range n, normalizedPartition j * natLogWeight (n - j - 1)) +
      ∑' k, normalizedPartition (n + k) * ENNReal.ofReal (log (k : ℝ)) := by
  exact ennreal_tsum_split_congr _ _ _ n (log_operator_head n) (log_operator_tail n)


lemma raw_log_operator_split (n : ℕ) :
    (∑' z : ℤ, F10.rawWeight z * ENNReal.ofReal (log ((n : ℝ) + 2 + z))) =
      (4 : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range n, normalizedPartition j * natLogWeight (n - j - 1)) +
      (4 : ℝ≥0∞)⁻¹ * (∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) * normalizedPartition j * natLogWeight (n + k)) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, normalizedPartition (n + k) * ENNReal.ofReal (log (k : ℝ)) := by
  rw [raw_weight_test]
  simp_rw [log_operator_face n]
  rw [log_operator_negative_split n]
  rw [mul_add]
  ac_rfl

lemma pointed_log_operator_identity (n : ℕ) :
    (∑' a, pointedStepCoefficient (n + 1) a natLogWeight) =
      (∑' z : ℤ, F10.rawWeight z * ENNReal.ofReal (log ((n : ℝ) + 2 + z))) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, normalizedPartition (n + k) *
        ENNReal.ofReal (nbLogMean k - log (k : ℝ)) := by
  rw [pointed_operator_three_terms (n + 1) (by omega), raw_log_operator_split]
  simp only [Nat.add_sub_cancel, show ∀ k : ℕ, n + 1 + k - 1 = n + k by omega,
    show ∀ j : ℕ, n + 1 - j - 2 = n - j - 1 by omega, nbLogMean_ennreal]
  have he (k : ℕ) : ENNReal.ofReal (nbLogMean k) = ENNReal.ofReal (log (k : ℝ)) +
      ENNReal.ofReal (nbLogMean k - log (k : ℝ)) := by
    rw [← ENNReal.ofReal_add (by exact_mod_cast lattice_log_nonneg (k : ℤ))
      (nbLogMean_error_nonneg k)]
    congr 1
    ring
  simp_rw [he, mul_add, ENNReal.tsum_add]
  ring

end CriticalFK.F14
