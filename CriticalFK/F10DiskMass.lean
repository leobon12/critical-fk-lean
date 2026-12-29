import CriticalFK.F10BinomialKernel
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.BigOperators.Fin

/-! Total mass of the critical disk recursion. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

def triangularEquiv : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.val, x.1 - x.2.val)
  invFun x := ⟨x.1 + x.2, ⟨x.1, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨j, k⟩
    have hk := k.isLt
    dsimp
    apply Sigma.ext
    · change k.val + (j - k.val) = j
      omega
    · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
      rfl
  right_inv x := by
    rcases x with ⟨a, b⟩
    simp

theorem tsum_triangle (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' a, ∑' b, f a b) =
      ∑' j, ∑ k ∈ Finset.range (j + 1), f k (j - k) := by
  rw [← ENNReal.tsum_prod, ← triangularEquiv.tsum_eq]
  rw [ENNReal.tsum_sigma']
  apply tsum_congr
  intro j
  simp only [triangularEquiv, Equiv.coe_fn_mk, tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun k => f k (j - k)) (j + 1)

theorem tsum_shift_triangle (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' p, ∑' k, f k (p + k)) =
      ∑' j, ∑ k ∈ Finset.range (j + 1), f k j := by
  rw [ENNReal.tsum_comm, tsum_triangle]
  apply tsum_congr
  intro j
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j := by simpa using hk
  rw [Nat.sub_add_cancel hk']

theorem tsum_convolution (f : ℕ → ℝ≥0∞) :
    (∑' j, ∑ k ∈ Finset.range (j + 1), f k * f (j - k)) =
      (∑' j, f j) * (∑' j, f j) := by
  rw [← tsum_triangle (fun a b => f a * f b)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem tsum_disk_bridge (f : ℕ → ℝ≥0∞) :
    (∑' p, ∑ i ∈ Finset.range p, f i * f (p - 1 - i)) =
      (∑' j, f j) * (∑' j, f j) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_sub_cancel]
  exact tsum_convolution f

theorem tsum_disk_face_reindex (f : ℕ → ℝ≥0∞) :
    (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * f l * f (p + k)) =
      ∑' j, ∑' l, f j * f l * (nbCumulative j l : ℝ≥0∞) := by
  rw [tsum_shift_triangle (fun k j => ∑' l, (nbKernel k l : ℝ≥0∞) * f l * f j)]
  apply tsum_congr
  intro j
  calc
    _ = ∑' k : Fin (j + 1), ∑' l, (nbKernel k l : ℝ≥0∞) * f l * f j := by
      rw [tsum_fintype]
      exact (Fin.sum_univ_eq_sum_range
        (fun k => ∑' l, (nbKernel k l : ℝ≥0∞) * f l * f j) (j + 1)).symm
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro l
      rw [tsum_fintype, coe_nbCumulative]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (nbKernel k l : ℝ≥0∞) * f l * f j) (j + 1)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

theorem tsum_disk_face_symmetry (f : ℕ → ℝ≥0∞) :
    (∑' j, ∑' l, f j * f l * (nbCumulative j l : ℝ≥0∞)) +
      (∑' j, ∑' l, f j * f l * (nbCumulative j l : ℝ≥0∞)) =
        (∑' j, f j) * (∑' j, f j) := by
  nth_rw 2 [ENNReal.tsum_comm]
  rw [← ENNReal.tsum_add]
  simp_rw [← ENNReal.tsum_add]
  calc
    _ = ∑' j, ∑' l, f j * f l := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro l
      rw [mul_comm (f l) (f j), ← mul_add, ← ENNReal.coe_add,
        nbCumulative_complement, ENNReal.coe_one, mul_one]
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem tsum_disk_face (f : ℕ → ℝ≥0∞) :
    (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * f l * f (p + k)) =
      (1 / 2) * ((∑' j, f j) * (∑' j, f j)) := by
  rw [tsum_disk_face_reindex, ← tsum_disk_face_symmetry]
  rw [mul_add, ← add_mul]
  have h : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (add_halves (1 : ℝ≥0))
  rw [h, one_mul]

theorem diskStep_sum (f : ℕ → ℝ≥0∞) :
    (∑' p, diskStep f p) = 1 + (1 / 4) * ((∑' p, f p) * (∑' p, f p)) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [diskStep, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, Nat.add_one_sub_one]
  congr 1
  simp_rw [show ∀ p k : ℕ, p + 1 + k - 1 = p + k by omega]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  simp_rw [show ∀ p i : ℕ, p + 1 - 2 - i = p - 1 - i by omega,
    ← coe_nbKernel]
  rw [tsum_disk_bridge, tsum_disk_face]
  calc
    _ = ((1 / 8 : ℝ≥0∞) + (1 / 4) * (1 / 2)) *
        ((∑' p, f p) * (∑' p, f p)) := by ring
    _ = _ := by
      congr 1
      simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
        (show (1 / 8 : ℝ≥0) + (1 / 4) * (1 / 2) = 1 / 4 by norm_num)

end CriticalFK.F10
