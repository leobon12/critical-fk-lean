import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The square of a nonnegative series is bounded by its ordered pairs. -/

set_option autoImplicit false
open scoped ENNReal
namespace CriticalFK.P1146

theorem tsum_ge_index (y : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' n, if m ≤ n then y n else 0) = ∑' j, y (j + m) := by
  have h := Summable.sum_add_tsum_nat_add' (f := fun n => if m ≤ n then y n else 0) (k := m)
    ENNReal.summable
  have h0 : (∑ i ∈ Finset.range m, if m ≤ i then y i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have hi' := Finset.mem_range.1 hi
      simp only [show ¬ m ≤ i by omega, ite_false]
  rw [h0, zero_add] at h
  rw [← h]
  refine tsum_congr fun j => ?_
  simp only [Nat.le_add_left, ite_true]

theorem sq_tsum_le (x : ℕ → ℝ≥0∞) :
    (∑' n, x n) ^ 2 ≤ 2 * ∑' m, x m * ∑' j, x (j + m) := by
  let F : ℕ → ℕ → ℝ≥0∞ := fun m n => if m ≤ n then x m * x n else 0
  have hord (m : ℕ) : (∑' n, F m n) = x m * ∑' j, x (j + m) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_ge_index (fun n => x m * x n) m
  have hsq : (∑' n, x n) ^ 2 = ∑' m, ∑' n, x m * x n := by
    rw [pow_two, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun m => ENNReal.tsum_mul_left.symm
  have hle : (∑' m, ∑' n, x m * x n) ≤ ∑' m, ∑' n, (F m n + F n m) := by
    refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun n => ?_
    rcases le_total m n with h | h
    · have hF : F m n = x m * x n := by simp only [F, h, ite_true]
      rw [hF]
      exact le_self_add
    · have hF : F n m = x m * x n := by simp only [F, h, ite_true, mul_comm]
      rw [hF]
      exact le_add_self
  have hadd : (∑' m, ∑' n, (F m n + F n m)) = (∑' m, ∑' n, F m n) + ∑' m, ∑' n, F n m := by
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun m => ENNReal.tsum_add
  rw [hsq]
  refine hle.trans (le_of_eq ?_)
  rw [hadd, ENNReal.tsum_comm (f := fun m n => F n m), ← two_mul]
  exact congrArg _ (tsum_congr hord)

end CriticalFK.P1146
