import CriticalFK.F10Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Atypical allocations in Lemma 11.8, with an explicit exponential error.
The proof is the finite binomial Chernoff argument, so no random-variable
representation or conditional-distribution assumptions are needed. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

private theorem binomial_centered_mgf (s : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range (s + 1), (Nat.choose s j : ℝ) * (1 / 2) ^ s *
      Real.exp (t * ((j : ℝ) - (s : ℝ) / 2))) = (Real.cosh (t / 2)) ^ s := by
  simp only [Real.cosh_eq, div_pow, one_pow]
  rw [add_pow]
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hjs : j ≤ s := by simpa using (Finset.mem_range.mp hj)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  have he : (j : ℝ) * (t / 2) + ((s - j : ℕ) : ℝ) * (-(t / 2)) =
      t * ((j : ℝ) - (s : ℝ) / 2) := by
    rw [Nat.cast_sub hjs]
    ring
  simp only [div_eq_mul_inv] at he
  rw [he]
  ring

private theorem allocation_indicator_bound (s j : ℕ) :
    (if 4 * j < s ∨ 3 * s < 4 * j then (1 : ℝ) else 0) ≤
      Real.exp (-(s : ℝ) / 4) *
        (Real.exp ((j : ℝ) - (s : ℝ) / 2) +
          Real.exp (-((j : ℝ) - (s : ℝ) / 2))) := by
  split_ifs with h
  · rcases h with h | h
    · have hj : 4 * (j : ℝ) < (s : ℝ) := by exact_mod_cast h
      have h1 : 1 ≤ Real.exp (-(s : ℝ) / 4) *
          Real.exp (-((j : ℝ) - (s : ℝ) / 2)) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      nlinarith [Real.exp_pos (-(s : ℝ) / 4),
        Real.exp_pos ((j : ℝ) - (s : ℝ) / 2)]
    · have hj : 3 * (s : ℝ) < 4 * (j : ℝ) := by exact_mod_cast h
      have h1 : 1 ≤ Real.exp (-(s : ℝ) / 4) *
          Real.exp ((j : ℝ) - (s : ℝ) / 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      nlinarith [Real.exp_pos (-(s : ℝ) / 4),
        Real.exp_pos (-((j : ℝ) - (s : ℝ) / 2))]
  · positivity

private theorem atypical_allocation_real_bound (s : ℕ) :
    (∑ j ∈ Finset.range (s + 1),
      if 4 * j < s ∨ 3 * s < 4 * j then
        (Nat.choose s j : ℝ) * (1 / 2) ^ s else 0) ≤
      2 * Real.exp (-(s : ℝ) / 8) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (s + 1),
        (Nat.choose s j : ℝ) * (1 / 2) ^ s *
          (Real.exp (-(s : ℝ) / 4) *
            (Real.exp ((j : ℝ) - (s : ℝ) / 2) +
              Real.exp (-((j : ℝ) - (s : ℝ) / 2)))) := by
      apply Finset.sum_le_sum
      intro j hj
      convert mul_le_mul_of_nonneg_left (allocation_indicator_bound s j)
        (show 0 ≤ (Nat.choose s j : ℝ) * (1 / 2) ^ s by positivity) using 1
      split_ifs <;> simp
    _ = Real.exp (-(s : ℝ) / 4) *
        ((Real.cosh (1 / 2)) ^ s + (Real.cosh (-1 / 2)) ^ s) := by
      rw [mul_add, ← binomial_centered_mgf s 1, ← binomial_centered_mgf s (-1)]
      simp only [one_mul, neg_one_mul]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = 2 * (Real.exp (-(s : ℝ) / 4) * (Real.cosh (1 / 2)) ^ s) := by
      rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.cosh_neg]
      ring
    _ ≤ 2 * (Real.exp (-(s : ℝ) / 4) * (Real.exp (1 / 8)) ^ s) := by
      gcongr
      simpa only [show (1 / 2 : ℝ) ^ 2 / 2 = 1 / 8 by norm_num] using
        Real.cosh_le_exp_half_sq (1 / 2)
    _ = 2 * Real.exp (-(s : ℝ) / 8) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring

/-- The exponentially small allocation error in Lemma 11.8. -/
theorem atypical_allocation_bound (s : ℕ) :
    atypicalAllocationMass s ≤ ENNReal.ofReal (2 * Real.exp (-(s : ℝ) / 8)) := by
  have h := ENNReal.ofReal_le_ofReal (atypical_allocation_real_bound s)
  convert h using 1
  unfold atypicalAllocationMass
  rw [ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp [ENNReal.ofReal_mul, ENNReal.ofReal_pow, ENNReal.inv_pow]
  · intro j hj
    split_ifs <;> positivity

#print axioms atypical_allocation_bound
end CriticalFK.F10
