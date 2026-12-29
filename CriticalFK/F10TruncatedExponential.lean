import CriticalFK.F10RawRealLaw
import CriticalFK.F10SignedDrift
import CriticalFK.F10TailEnvelope
import CriticalFK.F10ExponentialMaximal

/-! Exponential moments of the truncated actual increment law. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

def truncatedWeight (N : ℕ) (z : ℤ) : ℝ≥0∞ :=
  if z.natAbs ≤ N then rawWeight z else 0

def truncatedExponentialDifference (N : ℕ) (θ : ℝ) (z : ℤ) : ℝ :=
  if z.natAbs ≤ N then (rawWeight z).toReal * (Real.exp (θ * z) - 1) else 0

theorem truncatedWeight_sum_le (N : ℕ) : (∑' z : ℤ, truncatedWeight N z) ≤ 1 := by
  rw [← rawWeight_sum]
  apply ENNReal.tsum_le_tsum
  intro z
  unfold truncatedWeight
  split_ifs <;> simp

theorem cutoff_exponent_bound {N : ℕ} {θ : ℝ} (hθ : |θ| * N ≤ 1)
    {z : ℤ} (hz : z.natAbs ≤ N) : |θ * (z : ℝ)| ≤ 1 := by
  rw [abs_mul]
  have hz' : |(z : ℝ)| ≤ (N : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast hz
  exact (mul_le_mul_of_nonneg_left hz' (abs_nonneg _)).trans hθ

theorem truncatedExponentialDifference_summable {N : ℕ} {θ : ℝ}
    (hθ : |θ| * N ≤ 1) : Summable (truncatedExponentialDifference N θ) := by
  apply Summable.of_norm_bounded (rawWeight_real_summable.mul_right 2)
  intro z
  unfold truncatedExponentialDifference
  split_ifs with hz
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact (Real.abs_exp_sub_one_le (cutoff_exponent_bound hθ hz)).trans (by
      linarith [cutoff_exponent_bound hθ hz])
  · simp only [norm_zero]
    positivity

theorem truncatedExponentialDifference_sum {N : ℕ} {θ : ℝ}
    (hθ : |θ| * N ≤ 1) :
    (∑' z : ℤ, truncatedExponentialDifference N θ z) =
      ∑ n ∈ Finset.range (N + 1),
        ((rawWeight (n : ℤ)).toReal * (Real.exp (θ * n) - 1) +
        (rawWeight (-(n : ℤ))).toReal * (Real.exp (-θ * n) - 1)) := by
  rw [integer_tsum_pair (truncatedExponentialDifference_summable hθ)
    (by simp [truncatedExponentialDifference])]
  rw [tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn => by
    have h : ¬ n ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hn
    simp [truncatedExponentialDifference, h])]
  apply Finset.sum_congr rfl
  intro n hn
  have h : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  simp [truncatedExponentialDifference, h, neg_mul, mul_neg]

theorem exponential_pair_quadratic (θ : ℝ) (n : ℕ) (hθ : |θ * (n : ℝ)| ≤ 1) :
    (rawWeight (n : ℤ)).toReal * (Real.exp (θ * n) - 1) +
      (rawWeight (-(n : ℤ))).toReal * (Real.exp (-θ * n) - 1) ≤
        θ * rawDriftPair n + θ ^ 2 * ((n : ℝ) ^ 2 *
          ((rawWeight (n : ℤ)).toReal + (rawWeight (-(n : ℤ))).toReal)) := by
  have hp := (le_abs_self (Real.exp (θ * n) - 1 - θ * n)).trans
    (Real.abs_exp_sub_one_sub_id_le hθ)
  have hm := (le_abs_self (Real.exp (-θ * n) - 1 - (-θ * n))).trans
    (Real.abs_exp_sub_one_sub_id_le (by simpa only [neg_mul, abs_neg] using hθ))
  have h1 := mul_le_mul_of_nonneg_left hp (ENNReal.toReal_nonneg (a := rawWeight (n : ℤ)))
  have h2 := mul_le_mul_of_nonneg_left hm (ENNReal.toReal_nonneg (a := rawWeight (-(n : ℤ))))
  dsimp [rawDriftPair]
  nlinarith

theorem truncated_secondMoment_bound {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ,
      (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal ≤ C * Real.log (n + 2) ∧
      (n : ℝ) ^ 2 * (rawWeight (-(n : ℤ))).toReal ≤ C * Real.log (n + 2)) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 *
      ((rawWeight (n : ℤ)).toReal + (rawWeight (-(n : ℤ))).toReal)) ≤
        2 * C * (N + 1) * Real.log (N + 2) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (N + 1), 2 * C * Real.log (N + 2) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hn))
      have hl := Real.log_le_log (by positivity : (0 : ℝ) < n + 2) (by linarith : (n : ℝ) + 2 ≤ N + 2)
      have hmul := mul_le_mul_of_nonneg_left hl hC
      obtain ⟨hp, hm⟩ := hbound n
      nlinarith
    _ = _ := by simp; ring

theorem truncatedExponentialDifference_bound {N : ℕ} {θ C : ℝ}
    (hθ : |θ| * N ≤ 1) (hC : 0 ≤ C)
    (hbound : ∀ n : ℕ,
      (n : ℝ) ^ 2 * (rawWeight (n : ℤ)).toReal ≤ C * Real.log (n + 2) ∧
      (n : ℝ) ^ 2 * (rawWeight (-(n : ℤ))).toReal ≤ C * Real.log (n + 2)) :
    (∑' z : ℤ, truncatedExponentialDifference N θ z) ≤
      |θ| * rawDriftBound + θ ^ 2 * (2 * C * (N + 1) * Real.log (N + 2)) := by
  rw [truncatedExponentialDifference_sum hθ]
  calc
    _ ≤ ∑ n ∈ Finset.range (N + 1), (θ * rawDriftPair n + θ ^ 2 *
        ((n : ℝ) ^ 2 * ((rawWeight (n : ℤ)).toReal + (rawWeight (-(n : ℤ))).toReal))) := by
      apply Finset.sum_le_sum
      intro n hn
      apply exponential_pair_quadratic
      simpa using cutoff_exponent_bound hθ (show (n : ℤ).natAbs ≤ N by
        simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn))
    _ = θ * (∑ n ∈ Finset.range (N + 1), rawDriftPair n) + θ ^ 2 *
        (∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 *
          ((rawWeight (n : ℤ)).toReal + (rawWeight (-(n : ℤ))).toReal)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
      apply add_le_add
      · calc
          _ ≤ |θ * (∑ n ∈ Finset.range (N + 1), rawDriftPair n)| := le_abs_self _
          _ = |θ| * |∑ n ∈ Finset.range (N + 1), rawDriftPair n| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (rawDriftPair_sum_abs_le _) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (truncated_secondMoment_bound hC hbound N) (sq_nonneg θ)

end CriticalFK.F10
