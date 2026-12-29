import CriticalFK.F10Definitions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Normed

/-! The negative-binomial kernel and its complementary cumulative identity. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.F10

def nbKernel (k l : ℕ) : ℝ≥0 :=
  (Nat.choose (k + l) l : ℝ≥0) * (1 / 2) ^ (k + l + 1)

def nbCumulative (j l : ℕ) : ℝ≥0 :=
  ∑ k ∈ Finset.range (j + 1), nbKernel k l

theorem nbKernel_zero (l : ℕ) : nbKernel 0 l = (1 / 2) ^ (l + 1) := by
  simp [nbKernel]

theorem nbKernel_right_zero (k : ℕ) : nbKernel k 0 = (1 / 2) ^ (k + 1) := by
  simp [nbKernel]

theorem nbKernel_pascal (k l : ℕ) :
    nbKernel (k + 1) (l + 1) =
      (1 / 2) * (nbKernel k (l + 1) + nbKernel (k + 1) l) := by
  unfold nbKernel
  have hc : Nat.choose (k + 1 + (l + 1)) (l + 1) =
      Nat.choose (k + l + 1) l + Nat.choose (k + l + 1) (l + 1) := by
    have heq : k + 1 + (l + 1) = (k + l + 1) + 1 := by omega
    rw [heq, Nat.choose_succ_succ']
  rw [hc, Nat.cast_add]
  have ha : k + 1 + (l + 1) + 1 = (k + l + 2) + 1 := by omega
  have hb : k + (l + 1) + 1 = k + l + 2 := by omega
  have hd : k + 1 + l + 1 = k + l + 2 := by omega
  have he : k + (l + 1) = k + l + 1 := by omega
  have hf : k + 1 + l = k + l + 1 := by omega
  rw [ha, hb, hd, he, hf, pow_succ]
  ring

theorem nbCumulative_zero (l : ℕ) : nbCumulative 0 l = nbKernel 0 l := by
  simp [nbCumulative]

theorem nbCumulative_succ (j l : ℕ) :
    nbCumulative (j + 1) l = nbCumulative j l + nbKernel (j + 1) l := by
  simp [nbCumulative, Finset.sum_range_succ]

theorem nbCumulative_pascal (j l : ℕ) :
    nbCumulative (j + 1) (l + 1) =
      (1 / 2) * (nbCumulative j (l + 1) + nbCumulative (j + 1) l) := by
  unfold nbCumulative
  rw [Finset.sum_range_succ' (fun k => nbKernel k (l + 1)) (j + 1)]
  simp_rw [nbKernel_pascal, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun k => nbKernel k l) (j + 1)]
  simp only [nbKernel_zero, pow_succ]
  ring

theorem nbCumulative_boundary (j : ℕ) :
    nbCumulative j 0 + nbKernel 0 j = 1 := by
  induction j with
  | zero => norm_num [nbCumulative_zero, nbKernel_zero]
  | succ j ih =>
    rw [nbCumulative_succ, nbKernel_zero, nbKernel_right_zero]
    rw [nbKernel_zero] at ih
    rw [pow_succ]
    calc
      _ = nbCumulative j 0 + (1 / 2) ^ (j + 1) := by ring
      _ = 1 := ih

theorem nbCumulative_complement (j l : ℕ) :
    nbCumulative j l + nbCumulative l j = 1 := by
  induction j generalizing l with
  | zero =>
    rw [nbCumulative_zero, add_comm]
    exact nbCumulative_boundary l
  | succ j ih =>
    induction l with
    | zero =>
      rw [nbCumulative_zero]
      exact nbCumulative_boundary (j + 1)
    | succ l ihl =>
      rw [nbCumulative_pascal, nbCumulative_pascal]
      calc
        _ = (1 / 2) * ((nbCumulative j (l + 1) + nbCumulative (l + 1) j) +
            (nbCumulative (j + 1) l + nbCumulative l (j + 1))) := by ring
        _ = 1 := by rw [ih, ihl]; norm_num

theorem hasSum_nbKernel (l : ℕ) : HasSum (fun k => nbKernel k l) 1 := by
  rw [← NNReal.hasSum_coe]
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one l
    (r := (1 / 2 : ℝ)) (by norm_num)).mul_right ((1 / 2 : ℝ) ^ (l + 1))
  have hv : 1 / (1 - 1 / 2 : ℝ) ^ (l + 1) * (1 / 2) ^ (l + 1) = 1 := by
    norm_num
  rw [hv] at h
  simpa [nbKernel, pow_add, mul_assoc, Nat.add_assoc] using h

theorem tsum_nbKernel (l : ℕ) :
    (∑' k, (nbKernel k l : ℝ≥0∞)) = 1 := by
  rw [← ENNReal.coe_tsum (hasSum_nbKernel l).summable, (hasSum_nbKernel l).tsum_eq]
  rfl

theorem coe_nbKernel (k l : ℕ) :
    (nbKernel k l : ℝ≥0∞) =
      (Nat.choose (k + l) l : ℝ≥0∞) * (1 / 2) ^ (k + l + 1) := by
  simp [nbKernel, ENNReal.inv_pow]

theorem coe_nbCumulative (j l : ℕ) :
    (nbCumulative j l : ℝ≥0∞) =
      ∑ k ∈ Finset.range (j + 1), (nbKernel k l : ℝ≥0∞) := by
  simp [nbCumulative]

end CriticalFK.F10
