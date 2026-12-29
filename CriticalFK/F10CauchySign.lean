import CriticalFK.F10HalfIntegral

/-! Strict negativity of the symmetric Cauchy generator below the half exponent. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

theorem cauchyKernel_near_integrable {lambda : ℝ} (hl : 0 ≤ lambda) (hlh : lambda ≤ 1 / 2) :
    IntervalIntegrable (fun t : ℝ => symmetricBarrierKernel lambda t / t ^ 2) volume 0 1 := by
  apply IntervalIntegrable.mono_fun' (halfKernel_intervalIntegrable.const_mul (2 * lambda))
    ((symmetricBarrierKernel_measurable lambda).div (measurable_id.pow_const 2)).aestronglyMeasurable
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with t ht htne
  have ht0 : 0 < t := by simpa using ht.1
  have ht1 : t < 1 := lt_of_le_of_ne (by simpa using ht.2) htne
  dsimp only [Pi.div_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
    (symmetricBarrierKernel_near_nonneg hl ht0.le ht1) (sq_nonneg _))]
  have h := symmetricBarrierKernel_interpolation hl hlh ht0.le
  rw [if_pos ht1, sub_zero] at h
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h (sq_nonneg t)

theorem inverse_square_tail_integrable :
    IntegrableOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Ioi 1) := by
  convert! integrableOn_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) (c := 1) (by norm_num) using 1
  funext t
  simp [Real.rpow_neg, Real.rpow_two]

theorem inverse_square_tail_integral : (∫ t in Ioi (1 : ℝ), (1 : ℝ) / t ^ 2) = 1 := by
  have h := integral_Ioi_rpow_of_lt (a := -(2 : ℝ)) (by norm_num) (c := 1) (by norm_num)
  norm_num [Real.rpow_neg, Real.rpow_two] at h ⊢
  exact h

theorem cauchyKernel_far_integrable {lambda : ℝ} (hl : 0 ≤ lambda) :
    IntegrableOn (fun t : ℝ => symmetricBarrierKernel lambda t / t ^ 2) (Ioi 1) := by
  apply (inverse_square_tail_integrable.const_mul 2).mono'
    ((symmetricBarrierKernel_measurable lambda).div (measurable_id.pow_const 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  dsimp only [Pi.div_apply, id_eq]
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg t)]
  simpa only [mul_one_div] using
    div_le_div_of_nonneg_right (symmetricBarrierKernel_far_bound hl (mem_Ioi.mp ht).le) (sq_nonneg t)

theorem cauchyKernel_integrable {lambda : ℝ} (hl : 0 ≤ lambda) (hlh : lambda ≤ 1 / 2) :
    IntegrableOn (fun t : ℝ => symmetricBarrierKernel lambda t / t ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact (cauchyKernel_near_integrable hl hlh).1.union (cauchyKernel_far_integrable hl)

theorem cauchyKernel_integral_le {lambda : ℝ} (hl : 0 ≤ lambda) (hlh : lambda ≤ 1 / 2) :
    (∫ t in Ioi (0 : ℝ), symmetricBarrierKernel lambda t / t ^ 2) ≤ -1 + 2 * lambda := by
  have hnear : (∫ t in (0 : ℝ)..1, symmetricBarrierKernel lambda t / t ^ 2) ≤
      2 * lambda * (∫ t in (0 : ℝ)..1, symmetricBarrierKernel (1 / 2) t / t ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (cauchyKernel_near_integrable hl hlh) (halfKernel_intervalIntegrable.const_mul _)
    intro t ht
    have h := symmetricBarrierKernel_interpolation hl hlh ht.1.le
    rw [if_pos ht.2, sub_zero] at h
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h (sq_nonneg t)
  have hfar : (∫ t in Ioi (1 : ℝ), symmetricBarrierKernel lambda t / t ^ 2) ≤
      2 * lambda * (∫ t in Ioi (1 : ℝ), symmetricBarrierKernel (1 / 2) t / t ^ 2) -
        (1 - 2 * lambda) := by
    calc
      _ ≤ ∫ t in Ioi (1 : ℝ),
          2 * lambda * (symmetricBarrierKernel (1 / 2) t / t ^ 2) -
          (1 - 2 * lambda) * ((1 : ℝ) / t ^ 2) := by
        apply integral_mono_ae (cauchyKernel_far_integrable hl)
          ((halfKernel_upper_integrable.const_mul _).sub (inverse_square_tail_integrable.const_mul _))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 < t := ht
        have h := symmetricBarrierKernel_interpolation hl hlh (by linarith : 0 ≤ t)
        rw [if_neg (not_lt.mpr ht1.le)] at h
        dsimp only [Pi.sub_apply]
        convert! div_le_div_of_nonneg_right h (sq_nonneg t) using 1 <;> ring
      _ = _ := by
        rw [integral_sub (halfKernel_upper_integrable.const_mul _) (inverse_square_tail_integrable.const_mul _),
          integral_const_mul, integral_const_mul, inverse_square_tail_integral, mul_one]
  rw [← intervalIntegral.integral_interval_add_Ioi'
    (cauchyKernel_near_integrable hl hlh) (cauchyKernel_far_integrable hl)]
  have hz := halfKernel_integral_zero
  rw [← intervalIntegral.integral_interval_add_Ioi' halfKernel_intervalIntegrable halfKernel_upper_integrable] at hz
  nlinarith

theorem cauchyKernel_integral_negative {lambda : ℝ} (hl : 0 ≤ lambda) (hlh : lambda < 1 / 2) :
    (∫ t in Ioi (0 : ℝ), symmetricBarrierKernel lambda t / t ^ 2) < 0 := by
  have h := cauchyKernel_integral_le hl hlh.le
  linarith

end CriticalFK.F10
