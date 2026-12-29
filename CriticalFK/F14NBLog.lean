import CriticalFK.F14NBMoments
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace CriticalFK.F14
open Real Filter
open scoped Topology

noncomputable def nbLogMean (k : ℕ) : ℝ :=
  ∑' j : ℕ, (F10.nbKernel k j : ℝ) * log ((j : ℝ) + 1)

lemma nbLogMean_summable (k : ℕ) :
    Summable (fun j : ℕ => (F10.nbKernel k j : ℝ) * log ((j : ℝ) + 1)) := by
  apply Summable.of_nonneg_of_le (fun j => mul_nonneg (NNReal.coe_nonneg _)
    (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith))) _ (nbKernel_real_mean k).summable
  intro j
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  have h := log_le_sub_one_of_pos (show 0 < (j : ℝ) + 1 by positivity)
  linarith

lemma nbLogMean_nonneg (k : ℕ) : 0 ≤ nbLogMean k := by
  apply tsum_nonneg
  intro j
  exact mul_nonneg (NNReal.coe_nonneg _) (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) j; linarith))

lemma nbLogMean_le_mean (k : ℕ) : nbLogMean k ≤ (k : ℝ) + 1 := by
  rw [← (nbKernel_real_mean k).tsum_eq]
  apply (nbLogMean_summable k).tsum_le_tsum _ (nbKernel_real_mean k).summable
  intro j
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  have h := log_le_sub_one_of_pos (show 0 < (j : ℝ) + 1 by positivity)
  linarith

lemma nbLogMean_lower (k : ℕ) (hk : 0 < k) : log (k : ℝ) ≤ nbLogMean k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 := (nbKernel_real_hasSum k).summable
  have hsi := nbKernel_inverse_summable k
  have hslog := nbLogMean_summable k
  have hb (j : ℕ) : (F10.nbKernel k j : ℝ) * log k ≤
      (F10.nbKernel k j : ℝ) * log ((j : ℝ) + 1) +
        (k : ℝ) * ((F10.nbKernel k j : ℝ) / ((j : ℝ) + 1)) - (F10.nbKernel k j : ℝ) := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have h := log_le_sub_one_of_pos (div_pos hk0 hj)
    rw [log_div hk0.ne' hj.ne'] at h
    calc
      _ ≤ (F10.nbKernel k j : ℝ) * (log ((j : ℝ) + 1) + ((k : ℝ) / ((j : ℝ) + 1) - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _)
      _ = _ := by ring
  have hsmajor := (hslog.add (hsi.mul_left (k : ℝ))).sub hs0
  have h := (hs0.mul_right (log (k : ℝ))).tsum_le_tsum hb hsmajor
  rw [tsum_mul_right, (nbKernel_real_hasSum k).tsum_eq, one_mul,
    (hslog.add (hsi.mul_left (k : ℝ))).tsum_sub hs0,
    hslog.tsum_add (hsi.mul_left (k : ℝ)), tsum_mul_left,
    (nbKernel_real_hasSum k).tsum_eq] at h
  have hi := mul_le_mul_of_nonneg_left (nbKernel_inverse_bound k hk) hk0.le
  rw [mul_inv_cancel₀ hk0.ne'] at hi
  change log (k : ℝ) ≤ nbLogMean k + _ - 1 at h
  linarith

lemma nbLogMean_upper (k : ℕ) (hk : 0 < k) :
    nbLogMean k ≤ log (k : ℝ) + 2 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 := (nbKernel_real_hasSum k).summable
  have hs1 := (nbKernel_real_mean k).summable
  have hslog := nbLogMean_summable k
  have hb (j : ℕ) : (F10.nbKernel k j : ℝ) * log ((j : ℝ) + 1) ≤
      (F10.nbKernel k j : ℝ) * log k +
        ((F10.nbKernel k j : ℝ) * (j : ℝ) + (F10.nbKernel k j : ℝ)) / k -
          (F10.nbKernel k j : ℝ) := by
    have hj : 0 < (j : ℝ) + 1 := by positivity
    have h := log_le_sub_one_of_pos (div_pos hj hk0)
    rw [log_div hj.ne' hk0.ne'] at h
    calc
      _ ≤ (F10.nbKernel k j : ℝ) * (log (k : ℝ) + (((j : ℝ) + 1) / k - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _)
      _ = _ := by ring
  have hsmajor := ((hs0.mul_right (log (k : ℝ))).add ((hs1.add hs0).div_const (k : ℝ))).sub hs0
  have h := hslog.tsum_le_tsum hb hsmajor
  rw [((hs0.mul_right (log (k : ℝ))).add ((hs1.add hs0).div_const (k : ℝ))).tsum_sub hs0,
    (hs0.mul_right (log (k : ℝ))).tsum_add ((hs1.add hs0).div_const (k : ℝ)),
    tsum_mul_right, tsum_div_const, hs1.tsum_add hs0,
    (nbKernel_real_hasSum k).tsum_eq, (nbKernel_real_mean k).tsum_eq, one_mul] at h
  have he : log (k : ℝ) + ((k : ℝ) + 1 + 1) / k - 1 = log (k : ℝ) + 2 / k := by
    field_simp
    ring
  exact h.trans_eq he

lemma nbLogMean_error_nonneg (k : ℕ) : 0 ≤ nbLogMean k - log (k : ℝ) := by
  by_cases hk : k = 0
  · subst k; simpa using nbLogMean_nonneg 0
  · exact sub_nonneg.mpr (nbLogMean_lower k (Nat.pos_of_ne_zero hk))

lemma nbLogMean_error_bound (k : ℕ) : nbLogMean k - log (k : ℝ) ≤ 2 := by
  by_cases hk : k = 0
  · subst k
    have h := nbLogMean_le_mean 0
    norm_num at h ⊢
    linarith
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have h := nbLogMean_upper k hk0
    have hi : (2 : ℝ) / k ≤ 2 := div_le_self (by norm_num) hk1
    linarith

lemma nbLogMean_error_tendsto :
    Tendsto (fun k : ℕ => nbLogMean k - log (k : ℝ)) atTop (𝓝 0) := by
  have hz : Tendsto (fun k : ℕ => (2 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall nbLogMean_error_nonneg) _ hz
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h := nbLogMean_upper k hk
  linarith

end CriticalFK.F14
