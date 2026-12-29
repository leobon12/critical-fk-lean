import CriticalFK.F10HalfPrimitive
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact cancellation of the half-power Cauchy barrier integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

theorem halfUpperPrimitive_tendsto : Tendsto halfUpperPrimitive atTop (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hr : Tendsto (fun t : ℝ => Real.sqrt (1 + t) / Real.sqrt t) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero).sqrt
    norm_num only [add_zero, Real.sqrt_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← Real.sqrt_div (by linarith : 0 ≤ 1 + t)]
    congr 1
    field_simp
    ring
  have hs : Tendsto (fun t : ℝ => Real.sqrt (1 + t) / t) atTop (𝓝 0) := by
    have h := hr.mul hi
    norm_num only [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hp := Real.sqrt_pos.2 ht
    have hsq := Real.sq_sqrt ht.le
    field_simp
    nlinarith [hsq]
  have ht := (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).sub hs).add
    ((hi.add hr).log (by norm_num : (0 : ℝ) + 1 ≠ 0))
  norm_num only [sub_zero, zero_add, Real.log_one, add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
  have hp : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have ha : 0 < 1 + Real.sqrt (1 + t) := by positivity
  have heq : (Real.sqrt t)⁻¹ + Real.sqrt (1 + t) / Real.sqrt t =
      (1 + Real.sqrt (1 + t)) / Real.sqrt t := by ring
  rw [heq, Real.log_div ha.ne' hp.ne', Real.log_sqrt ht0.le]
  unfold halfUpperPrimitive
  simp only [id_eq]
  ring

theorem halfPrimitive_agree : halfLowerPrimitive 1 = halfUpperPrimitive 1 := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hne : 1 + Real.sqrt 2 ≠ 0 := by positivity
  norm_num [halfLowerPrimitive, halfRootPrimitive, halfUpperPrimitive]
  field_simp
  nlinarith [hs]

theorem halfKernel_intervalIntegrable :
    IntervalIntegrable (fun t : ℝ => symmetricBarrierKernel (1 / 2) t / t ^ 2) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  exact intervalIntegral.integrableOn_deriv_of_nonneg halfLowerPrimitive_continuous.continuousOn
    (fun _ ht => halfLowerPrimitive_hasDerivAt ht)
    (fun t ht => div_nonneg (symmetricBarrierKernel_near_nonneg (by norm_num) ht.1.le ht.2) (sq_nonneg _))

theorem halfKernel_lower_integral :
    (∫ t in (0 : ℝ)..1, symmetricBarrierKernel (1 / 2) t / t ^ 2) = halfLowerPrimitive 1 := by
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : ℝ) ≤ 1) halfLowerPrimitive_continuous.continuousOn
    (fun _ ht => halfLowerPrimitive_hasDerivAt ht) halfKernel_intervalIntegrable

theorem halfKernel_upper_integrable :
    IntegrableOn (fun t : ℝ => symmetricBarrierKernel (1 / 2) t / t ^ 2) (Ioi 1) := by
  have hi := integrableOn_Ioi_deriv_of_nonpos'
    (a := (1 : ℝ)) (g := halfUpperPrimitive)
    (g' := fun t : ℝ => ((1 + t) ^ (-(1 / 2 : ℝ)) - 2) / t ^ 2)
    (fun t ht => halfUpperPrimitive_hasDerivAt (by linarith [mem_Ici.mp ht]))
    (fun t ht => by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have h := Real.rpow_le_one_of_one_le_of_nonpos
        (show 1 ≤ 1 + t by linarith [mem_Ioi.mp ht]) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      linarith)
    halfUpperPrimitive_tendsto
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [symmetricBarrierKernel, not_lt.mpr (le_of_lt (mem_Ioi.mp ht))]

theorem halfKernel_upper_integral :
    (∫ t in Ioi (1 : ℝ), symmetricBarrierKernel (1 / 2) t / t ^ 2) = -halfUpperPrimitive 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonpos'
    (a := (1 : ℝ)) (g := halfUpperPrimitive)
    (g' := fun t : ℝ => ((1 + t) ^ (-(1 / 2 : ℝ)) - 2) / t ^ 2)
    (fun t ht => halfUpperPrimitive_hasDerivAt (by linarith [mem_Ici.mp ht]))
    (fun t ht => by
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      have h := Real.rpow_le_one_of_one_le_of_nonpos
        (show 1 ≤ 1 + t by linarith [mem_Ioi.mp ht]) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      linarith)
    halfUpperPrimitive_tendsto
  rw [zero_sub] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp [symmetricBarrierKernel, not_lt.mpr (le_of_lt (mem_Ioi.mp ht))]

theorem halfKernel_integrable :
    IntegrableOn (fun t : ℝ => symmetricBarrierKernel (1 / 2) t / t ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact halfKernel_intervalIntegrable.1.union halfKernel_upper_integrable

theorem halfKernel_integral_zero :
    (∫ t in Ioi (0 : ℝ), symmetricBarrierKernel (1 / 2) t / t ^ 2) = 0 := by
  rw [← intervalIntegral.integral_interval_add_Ioi' halfKernel_intervalIntegrable halfKernel_upper_integrable,
    halfKernel_lower_integral, halfKernel_upper_integral, halfPrimitive_agree]
  ring

end CriticalFK.F10
