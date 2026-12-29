import CriticalFK.F14RunSums
import Mathlib.Algebra.BigOperators.Intervals

namespace CriticalFK.F14
open scoped ENNReal

def sideBoolEquiv : Side ≃ Bool where
  toFun | .left => false | .right => true
  invFun | false => .left | true => .right
  left_inv := by intro s; cases s <;> rfl
  right_inv := by intro b; cases b <;> rfl

theorem tsum_side (f : Side → ℝ≥0∞) : ∑' s, f s = f .left + f .right := by
  have h := sideBoolEquiv.symm.tsum_eq f
  simpa [sideBoolEquiv, add_comm] using h.symm

def stepSumEquiv : Step ≃ (Side × ℕ) ⊕ (Side × List ℕ) where
  toFun | .bridge s j => .inl (s, j) | .face s runs => .inr (s, runs)
  invFun | .inl (s, j) => .bridge s j | .inr (s, runs) => .face s runs
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro x; rcases x with ⟨s, j⟩ | ⟨s, runs⟩ <;> rfl

theorem tsum_step (f : Step → ℝ≥0∞) :
    ∑' a, f a = (∑' s, ∑' j, f (.bridge s j)) +
      ∑' s, ∑' runs, f (.face s runs) := by
  have h := stepSumEquiv.symm.tsum_eq f
  rw [← h]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change (∑' i : Side × ℕ, f (.bridge i.1 i.2)) +
    (∑' i : Side × List ℕ, f (.face i.1 i.2)) = _
  exact congrArg₂ (· + ·)
    (ENNReal.tsum_prod (f := fun s j => f (.bridge s j)))
    (ENNReal.tsum_prod (f := fun s runs => f (.face s runs)))

theorem reflected_balanced_sum (n : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.range (n + 1),
      ((if j ≤ n - j then f j + f (n - j) else 0) +
        (if j < n - j then f j + f (n - j) else 0))) =
      2 * ∑ j ∈ Finset.range (n + 1), f j := by
  let A := fun j => (if j ≤ n - j then f j else 0) + (if j < n - j then f j else 0)
  let B := fun j => (if j ≤ n - j then f (n - j) else 0) +
    (if j < n - j then f (n - j) else 0)
  have hsplit (j : ℕ) :
      (if j ≤ n - j then f j + f (n - j) else 0) +
      (if j < n - j then f j + f (n - j) else 0) = A j + B j := by
    dsimp [A, B]
    split_ifs <;> ring
  have href : (∑ j ∈ Finset.range (n + 1), B j) =
      ∑ j ∈ Finset.range (n + 1), B (n - j) := by
    simpa using (Finset.sum_range_reflect B (n + 1)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, href, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := by simpa using (Finset.mem_range.mp hj)
  have hinv : n - (n - j) = j := by omega
  dsimp [A, B]
  rw [hinv]
  rcases lt_trichotomy j (n - j) with h | h | h
  · simp [h.le, h, not_le.mpr h, not_lt.mpr h.le, two_mul]
  · have hle : j ≤ n - j := h.le
    have hge : n - j ≤ j := h.ge
    have hnl : ¬ j < n - j := not_lt.mpr hge
    have hng : ¬ n - j < j := not_lt.mpr hle
    simp only [if_pos hle, if_pos hge, if_neg hnl, if_neg hng, add_zero]
    rw [two_mul]
  · simp [h.le, h, not_le.mpr h, not_lt.mpr h.le, two_mul]

end CriticalFK.F14
