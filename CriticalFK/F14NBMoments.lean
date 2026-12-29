import CriticalFK.F14RunKernel
import CriticalFK.F14RunCentered

namespace CriticalFK.F14
open scoped ENNReal

lemma nbKernel_symm (k j : ℕ) : F10.nbKernel k j = F10.nbKernel j k := by
  unfold F10.nbKernel
  rw [← Nat.choose_symm_add (a := k) (b := j), Nat.add_comm k j]

lemma nbKernel_real_hasSum (k : ℕ) : HasSum (fun j => (F10.nbKernel k j : ℝ)) 1 := by
  simp_rw [nbKernel_symm k]
  exact NNReal.hasSum_coe.mpr (F10.hasSum_nbKernel k)

lemma nbKernel_real_mean (k : ℕ) :
    HasSum (fun j => (F10.nbKernel k j : ℝ) * j) ((k : ℝ) + 1) := by
  have h : (∑' j : ℕ, (F10.nbKernel k j : ℝ≥0∞) * j) = k + 1 := by
    rw [← runLaw_sum_test k (fun j => (j : ℝ≥0∞)), runLaw_mean]
    push_cast
    rfl
  have hfin : (∑' j : ℕ, (F10.nbKernel k j : ℝ≥0∞) * j) ≠ ⊤ := by rw [h]; finiteness
  have hh := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (fun j => ne_top_of_le_ne_top hfin (ENNReal.le_tsum j)), h] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    ENNReal.toReal_add (by finiteness : (k : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_one] using hh

lemma nbKernel_inverse_shift (k j : ℕ) :
    (F10.nbKernel (k + 1) j : ℝ) / ((j : ℝ) + 1) =
      (F10.nbKernel k (j + 1) : ℝ) / ((k : ℝ) + 1) := by
  have hc : (Nat.choose (k + 1 + j) (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (Nat.choose (k + 1 + j) j : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast (show Nat.choose (k + 1 + j) (j + 1) * (j + 1) =
      Nat.choose (k + 1 + j) j * (k + 1) by
        simpa only [Nat.add_sub_cancel] using Nat.choose_succ_right_eq (k + 1 + j) j)
  simp only [F10.nbKernel, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [show k + (j + 1) = k + 1 + j by omega]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (1 / 2 : ℝ) ^ (k + 1 + j + 1)) hc]

lemma nbKernel_inverse_summable (k : ℕ) :
    Summable (fun j => (F10.nbKernel k j : ℝ) / ((j : ℝ) + 1)) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (nbKernel_real_hasSum k).summable
  intro j
  apply div_le_self (NNReal.coe_nonneg _)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

lemma nbKernel_inverse_bound (k : ℕ) (hk : 0 < k) :
    (∑' j, (F10.nbKernel k j : ℝ) / ((j : ℝ) + 1)) ≤ (k : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  simp_rw [Nat.succ_eq_add_one, nbKernel_inverse_shift]
  rw [tsum_div_const, Nat.cast_add, Nat.cast_one]
  have hs := (nbKernel_real_hasSum k).summable
  have hh : (∑' j, (F10.nbKernel k (j + 1) : ℝ)) ≤ 1 := by
    have he := hs.sum_add_tsum_nat_add 1
    simpa only [Finset.sum_range_one, zero_add, (nbKernel_real_hasSum k).tsum_eq] using
      (show (∑' j, (F10.nbKernel k (j + 1) : ℝ)) ≤ ∑' j, (F10.nbKernel k j : ℝ) by
        rw [← he]
        exact le_add_of_nonneg_left (by positivity))
  simpa only [one_div] using div_le_div_of_nonneg_right hh
    (show (0 : ℝ) ≤ k + 1 by positivity)

end CriticalFK.F14
