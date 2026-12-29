import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Tactic

noncomputable section
open Filter Topology

namespace CriticalFK.P31

lemma exp_tail_two (x : ℝ) :
    HasSum (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial)
      (Real.exp x - 1 - x) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp x)
  rw [← Real.exp_eq_exp_ℝ] at h
  have ht := (hasSum_nat_add_iff' 2).2 h
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using ht

lemma factorial_geometric (n : ℕ) :
    2 * (3 : ℝ) ^ n ≤ (n + 2).factorial := by
  have h := Nat.factorial_mul_pow_le_factorial (m := 2) (n := n)
  norm_num [Nat.add_comm n 2] at h ⊢
  exact_mod_cast h

/-- The precise remainder estimate responsible for the Bernstein constant. -/
theorem exp_remainder_bound {x b : ℝ} (hb : 0 ≤ b) (hb3 : b < 3)
    (hx : |x| ≤ b) :
    Real.exp x - 1 - x ≤ x ^ 2 / (2 * (1 - b / 3)) := by
  have hq : |b / 3| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hg := (hasSum_geometric_of_abs_lt_one hq).mul_left (x ^ 2 / 2)
  have hterm : ∀ n : ℕ, x ^ (n + 2) / (n + 2).factorial ≤
      x ^ 2 / 2 * (b / 3) ^ n := by
    intro n
    calc
      _ = x ^ 2 * x ^ n / (n + 2).factorial := by rw [pow_add]; ring
      _ ≤ x ^ 2 * b ^ n / (n + 2).factorial := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
        exact (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx n)
      _ ≤ x ^ 2 * b ^ n / (2 * 3 ^ n) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_geometric n)
      _ = _ := by rw [div_pow]; ring
  have hle := hasSum_le hterm (exp_tail_two x) hg
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using hle

theorem exp_remainder_nonneg (x : ℝ) : 0 ≤ Real.exp x - 1 - x := by
  linarith [Real.add_one_le_exp x]

end CriticalFK.P31
