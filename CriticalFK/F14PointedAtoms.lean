import CriticalFK.F14PointedSpine
import CriticalFK.F14VanishingAverage
import CriticalFK.F14ClockBand

namespace CriticalFK.F14
open Real Filter
open scoped Topology ENNReal

lemma pointedSpineKernel_atom_bound (p q : ℕ) :
    (pointedSpineKernel p q).toReal ≤ (vertexPotential q).toReal *
      (((segmentBudget p : ℝ) + 1) * criticalF p) := by
  have he : pointedSpineKernel p q ≤ normalizedPartition p * vertexPotential q *
      (segmentBudget p + 1 : ℕ) := by
    rw [pointedSpineKernel, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((ENNReal.le_tsum q).trans (expectedChildCount_total_le p)) zero_le
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (normalizedPartition_ne_top p) (vertexPotential_finite q)) (by finiteness)) he
  have hc : ((segmentBudget p + 1 : ℕ) : ℝ≥0∞).toReal = (segmentBudget p : ℝ) + 1 := by
    rw [ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hc] at h
  simp only [normalizedPartition, ENNReal.toReal_ofReal (criticalF_pos partition_finite p).le] at h
  nlinarith

lemma pointedSpineKernel_atom_tendsto (q : ℕ) :
    Tendsto (fun p => (pointedSpineKernel p q).toReal) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun p => pointedSpineKernel_atom_bound p q)
  simpa only [mul_zero] using segmentBudget_weight_tendsto.const_mul (vertexPotential q).toReal

lemma pointedSpineKernel_vanishing_test (e : ℕ → ℝ) {M : ℝ}
    (he : ∀ q, 0 ≤ e q) (hM : 0 ≤ M) (hb : ∀ q, e q ≤ M)
    (hl : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun p => ∑' q, (pointedSpineKernel p q).toReal * e q) atTop (𝓝 0) := by
  exact vanishing_weighted_average (fun p q => (pointedSpineKernel p q).toReal) e
    (fun _ _ => ENNReal.toReal_nonneg) he (fun p => (pointedSpineKernel_real_hasSum p).summable)
    (by norm_num : (0 : ℝ) ≤ 1) hM
    (Eventually.of_forall fun p => (pointedSpineKernel_real_hasSum p).tsum_eq.le)
    hb pointedSpineKernel_atom_tendsto hl

lemma pointedSpineKernel_zero_log_tendsto :
    Tendsto (fun p => (pointedSpineKernel p 0).toReal * log (p : ℝ)) atTop (𝓝 0) := by
  have hlim := criticalF_linear_tendsto.const_mul (2 + π ^ 2 / 2)
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop 2] with p hp
    exact mul_nonneg ENNReal.toReal_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ p by omega)))
  · filter_upwards [eventually_ge_atTop 2] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
    have hz : (vertexPotential 0).toReal = 1 := by simp [vertexPotential, normalizedPartition_zero]
    have hb := pointedSpineKernel_atom_bound p 0
    rw [hz, one_mul] at hb
    have ht := segmentBudget_clock_bound hp
    have ht' := mul_le_mul_of_nonneg_right ht hl.le
    have he : ((1 + π ^ 2 / 2) * logClock p) * log (p : ℝ) = (1 + π ^ 2 / 2) * p := by
      unfold logClock
      field_simp
    rw [he] at ht'
    have hlog := log_le_sub_one_of_pos hp0
    have hcount : ((segmentBudget p : ℝ) + 1) * log (p : ℝ) ≤ (2 + π ^ 2 / 2) * ((p : ℝ) + 2) := by
      nlinarith [sq_nonneg π]
    calc
      _ ≤ (((segmentBudget p : ℝ) + 1) * criticalF p) * log (p : ℝ) := mul_le_mul_of_nonneg_right hb hl.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcount (criticalF_pos partition_finite p).le]

end CriticalFK.F14
