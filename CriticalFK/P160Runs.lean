import CriticalFK.F14ProductSums
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! Sums over run vectors of given length: stars and bars. -/
open scoped ENNReal
namespace CriticalFK.P160
open Finset

theorem hockey (k m : ℕ) :
    ∑ q ∈ antidiagonal m, Nat.choose (k + q.2) q.2 = Nat.choose (k + 1 + m) m := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have : ∀ n, ∑ l ∈ range (n + 1), Nat.choose (k + l) l = Nat.choose (k + 1 + n) n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, show k + 1 + (n + 1) = (k + 1 + n) + 1 by omega,
        Nat.choose_succ_succ, show k + (n + 1) = k + 1 + n by omega]
  rw [← this m, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [show m - (m - i) = i by omega]

theorem tsum_convolution (c : ℕ → ℕ) (φ : ℕ → ℝ≥0∞) :
    ∑' a, ∑' l, (c l : ℝ≥0∞) * φ (a + l) =
      ∑' m, ((∑ q ∈ antidiagonal m, c q.2 : ℕ) : ℝ≥0∞) * φ m := by
  rw [← ENNReal.tsum_prod (f := fun a l => (c l : ℝ≥0∞) * φ (a + l)),
    ← HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [tsum_fintype, Nat.cast_sum, sum_mul, ← Finset.sum_coe_sort (antidiagonal m)]
  refine sum_congr rfl fun q _ => ?_
  have := mem_antidiagonal.1 q.2
  simp only [HasAntidiagonal.sigmaAntidiagonalEquivProd, Equiv.coe_fn_mk]
  rw [this]

/-- Run vectors with `k+1` entries, weighted by a function of their sum. -/
theorem tsum_runs (k : ℕ) (φ : ℕ → ℝ≥0∞) :
    ∑' r : List ℕ, (if r.length = k + 1 then φ r.sum else 0) =
      ∑' l, (Nat.choose (k + l) l : ℝ≥0∞) * φ l := by
  induction k generalizing φ with
  | zero =>
    rw [F14.tsum_list_cons _ (by simp)]
    refine tsum_congr fun a => ?_
    rw [tsum_eq_single []]
    · simp
    · intro r hr
      have : r.length ≠ 0 := by simpa using hr
      simp [this]
  | succ k ih =>
    rw [F14.tsum_list_cons _ (by simp)]
    have : ∀ a, ∑' r : List ℕ, (if (a :: r).length = k + 1 + 1 then φ (a :: r).sum else 0) =
        ∑' l, (Nat.choose (k + l) l : ℝ≥0∞) * φ (a + l) := by
      intro a
      rw [← ih fun n => φ (a + n)]
      simp only [List.length_cons, List.sum_cons, Nat.add_right_cancel_iff]
    simp only [this]
    rw [tsum_convolution]
    exact tsum_congr fun m => by rw [hockey]

/-- Sum over all nonempty run vectors. -/
theorem tsum_all_runs (φ : ℕ → ℕ → ℝ≥0∞) :
    ∑' r : List ℕ, (if 0 < r.length then φ r.length r.sum else 0) =
      ∑' k, ∑' l, (Nat.choose (k + l) l : ℝ≥0∞) * φ (k + 1) l := by
  simp only [← tsum_runs]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  cases r with
  | nil => simp
  | cons a r =>
    rw [tsum_eq_single r.length]
    · simp
    · intro k hk
      rw [ite_eq_right]
      simpa using fun h => hk h.symm

end CriticalFK.P160
