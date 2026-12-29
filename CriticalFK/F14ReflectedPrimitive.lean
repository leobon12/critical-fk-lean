import CriticalFK.F14ReflectedLog
import CriticalFK.F14SpinePV

namespace CriticalFK.F14
open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def reflectedLogPrimitive (t : ℝ) : ℝ :=
  ((t - 1) * log (1 - t) - (t + 1) * log (1 + t)) / t

lemma reflectedLogPrimitive_eq (t : ℝ) :
    reflectedLogPrimitive t =
      -(reflectedLog t / t) + log (1 - t) - log (1 + t) := by
  by_cases ht : t = 0
  · subst t; simp [reflectedLogPrimitive, reflectedLog]
  · unfold reflectedLogPrimitive reflectedLog
    field_simp
    ring

lemma reflectedLogPrimitive_continuousAt {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt reflectedLogPrimitive t := by
  have hm : Continuous (fun t : ℝ => (t - 1) * log (1 - t)) := by
    have h := (continuous_mul_log.comp ((continuous_const : Continuous (fun _ : ℝ => (1 : ℝ))).sub continuous_id)).neg
    convert h using 1
    funext x
    simp only [Function.comp_def, Pi.neg_apply, Pi.sub_apply, id_eq]
    ring
  have hp : Continuous (fun t : ℝ => (t + 1) * log (1 + t)) := by
    simpa only [Function.comp_def, id_eq, add_comm] using continuous_mul_log.comp (continuous_id.add_const 1)
  exact (hm.continuousAt.sub hp.continuousAt).div continuousAt_id ht

lemma reflectedLogPrimitive_hasDerivAt {t : ℝ} (ht : t ≠ 0)
    (hp : 1 + t ≠ 0) (hm : 1 - t ≠ 0) :
    HasDerivAt reflectedLogPrimitive (reflectedLog t / t ^ 2) t := by
  have hd := (((hasDerivAt_id t).sub_const 1).mul
    (((hasDerivAt_id t).const_sub 1).log hm)).sub
    (((hasDerivAt_id t).add_const 1).mul
      (((hasDerivAt_id t).const_add 1).log hp))
  convert! hd.div (hasDerivAt_id t) ht using 1
  simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
  unfold reflectedLog
  field_simp
  ring

lemma reflectedLogPrimitive_one : reflectedLogPrimitive 1 = -2 * log 2 := by
  norm_num [reflectedLogPrimitive]

lemma reflectedLogPrimitive_zero_limit :
    Tendsto reflectedLogPrimitive (𝓝[>] 0) (𝓝 0) := by
  have hq : Tendsto (fun t : ℝ => reflectedLog t / t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [reflectedLog, add_comm] using log_symmetric_quotient_zero
  have hm : Tendsto (fun t : ℝ => log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => log (1 - t)) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun t : ℝ => log (1 + t)) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => log (1 + t)) 0 := by fun_prop (disch := norm_num)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [← reflectedLogPrimitive_eq, neg_zero, add_zero, sub_zero] using (hq.neg.add hm).sub hp

lemma reflectedLogPrimitive_atTop :
    Tendsto reflectedLogPrimitive atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => log (1 + t) / t) atTop (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp hs
    simpa [Function.comp_def] using h
  have hm : Tendsto (fun t : ℝ => log (t - 1) / t) atTop (𝓝 0) := by
    have hs : Tendsto (fun t : ℝ => t - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 (by norm_num)).comp hs
    simpa [Function.comp_def] using h
  have hr : Tendsto (fun t : ℝ => (t - 1) / (1 + t)) atTop (𝓝 1) := by
    have h : Tendsto (fun t : ℝ => 1 - 2 / (1 + t)) atTop (𝓝 1) := by
      have hs : Tendsto (fun t : ℝ => 1 + t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, sub_zero] using tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp hs).const_mul 2)
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
    ring
  have hl := (continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hr
  have hh := (hp.add hm).neg.add hl
  simp only [add_zero, neg_zero, log_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp only [Function.comp_def]
  rw [reflectedLogPrimitive_eq, reflectedLog,
    show 1 - t = -(t - 1) by ring, log_neg_eq_log,
    log_div (by linarith : t - 1 ≠ 0) (by linarith : 1 + t ≠ 0)]
  ring

end CriticalFK.F14
