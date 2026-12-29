import CriticalFK.F14NBMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace CriticalFK.F14
open Real

lemma small_rpow_le_one_add {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ 1 + x := by
  by_cases hx1 : x ≤ 1
  · exact (rpow_le_one hx hx1 hθ).trans (by linarith)
  · have h := rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx1)) hθ1
    simp only [rpow_one] at h
    linarith

lemma power_scale_bound {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) : x ^ θ ≤ y ^ θ * (1 + x / y) := by
  have h := small_rpow_le_one_add (div_nonneg hx.le hy.le) hθ hθ1
  rw [div_rpow hx.le hy.le, div_le_iff₀ (rpow_pos_of_pos hy θ)] at h
  simpa only [mul_comm] using h

lemma nbKernel_power_summable (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Summable (fun j => (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ θ) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _
    (((nbKernel_real_hasSum k).summable.mul_right 2).add (nbKernel_real_mean k).summable)
  intro j
  have h := small_rpow_le_one_add (show 0 ≤ (j : ℝ) + 1 by positivity) hθ hθ1
  nlinarith [mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg (F10.nbKernel k j))]

lemma nbKernel_positive_power_bound (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' j, (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ θ) ≤
      3 * ((k : ℝ) + 1) ^ θ := by
  have hs := (nbKernel_real_hasSum k).summable
  have hm := (nbKernel_real_mean k).summable
  have hb (j : ℕ) : (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ θ ≤
      ((k : ℝ) + 1) ^ θ * ((F10.nbKernel k j : ℝ) +
        ((F10.nbKernel k j : ℝ) * j + (F10.nbKernel k j : ℝ)) / ((k : ℝ) + 1)) := by
    have h := mul_le_mul_of_nonneg_left
      (power_scale_bound (show 0 < (j : ℝ) + 1 by positivity)
        (show 0 < (k : ℝ) + 1 by positivity) hθ hθ1) (NNReal.coe_nonneg (F10.nbKernel k j))
    exact h.trans_eq (by ring)
  have hsum := (nbKernel_power_summable k hθ hθ1).tsum_le_tsum hb
    ((hs.add ((hm.add hs).div_const ((k : ℝ) + 1))).mul_left _)
  rw [tsum_mul_left, hs.tsum_add ((hm.add hs).div_const _), tsum_div_const,
    hm.tsum_add hs, (nbKernel_real_hasSum k).tsum_eq, (nbKernel_real_mean k).tsum_eq] at hsum
  have hk : (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) - 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hquot : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  nlinarith [rpow_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) θ]

lemma nbKernel_negative_power_summable (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    Summable (fun j => (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ (-θ)) := by
  apply Summable.of_nonneg_of_le (fun j => by positivity) _ (nbKernel_real_hasSum k).summable
  intro j
  apply mul_le_of_le_one_right (NNReal.coe_nonneg _)
  exact rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (by linarith)

lemma nbKernel_negative_power_bound (k : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (∑' j, (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ (-θ)) ≤
      3 * ((k : ℝ) + 1) ^ (-θ) := by
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero, zero_add, one_rpow, mul_one]
    apply le_trans _ (by norm_num : (1 : ℝ) ≤ 3)
    conv_rhs => rw [← (nbKernel_real_hasSum 0).tsum_eq]
    apply (nbKernel_negative_power_summable 0 hθ).tsum_le_tsum _ (nbKernel_real_hasSum 0).summable
    intro j
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _)
      (rpow_le_one_of_one_le_of_nonpos (by have := Nat.cast_nonneg (α := ℝ) j; linarith) (by linarith))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hs := (nbKernel_real_hasSum k).summable
  have hi := nbKernel_inverse_summable k
  have hb (j : ℕ) : (F10.nbKernel k j : ℝ) * ((j : ℝ) + 1) ^ (-θ) ≤
      ((k : ℝ) + 1) ^ (-θ) * ((F10.nbKernel k j : ℝ) +
        ((k : ℝ) + 1) * ((F10.nbKernel k j : ℝ) / ((j : ℝ) + 1))) := by
    have h := power_scale_bound (show 0 < ((j : ℝ) + 1)⁻¹ by positivity)
      (show 0 < ((k : ℝ) + 1)⁻¹ by positivity) hθ hθ1
    rw [inv_rpow (by positivity), inv_rpow (by positivity), ← rpow_neg (by positivity),
      ← rpow_neg (by positivity)] at h
    have hh := mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg (F10.nbKernel k j))
    apply hh.trans_eq
    field_simp
  have hsum := (nbKernel_negative_power_summable k hθ).tsum_le_tsum hb
    ((hs.add (hi.mul_left ((k : ℝ) + 1))).mul_left _)
  rw [tsum_mul_left, hs.tsum_add (hi.mul_left _), tsum_mul_left,
    (nbKernel_real_hasSum k).tsum_eq] at hsum
  have hrec := mul_le_mul_of_nonneg_left (nbKernel_inverse_bound k (Nat.pos_of_ne_zero hk))
    (show 0 ≤ (k : ℝ) + 1 by positivity)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hquot : ((k : ℝ) + 1) * (k : ℝ)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hk0]
    linarith
  have hr := rpow_nonneg (show 0 ≤ (k : ℝ) + 1 by positivity) (-θ)
  nlinarith

end CriticalFK.F14
