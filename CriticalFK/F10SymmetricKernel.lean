import CriticalFK.F10BarrierTaylor
import CriticalFK.F10SignedDrift

/-! The paired jump kernel, its quadratic cancellation, and its asymmetric error. -/
noncomputable section
open Set Filter
open scoped Topology
namespace CriticalFK.F10

def symmetricBarrierKernel (lambda t : ℝ) : ℝ :=
  (1 + t) ^ (-lambda) + (if t < 1 then (1 - t) ^ (-lambda) else 0) - 2

@[simp] theorem symmetricBarrierKernel_zero (lambda : ℝ) :
    symmetricBarrierKernel lambda 0 = 0 := by norm_num [symmetricBarrierKernel]

theorem symmetricBarrierKernel_measurable (lambda : ℝ) :
    Measurable (symmetricBarrierKernel lambda) := by
  unfold symmetricBarrierKernel
  apply Measurable.sub _ measurable_const
  apply Measurable.add (by fun_prop)
  exact Measurable.ite measurableSet_Iio (by fun_prop) measurable_const

theorem symmetricBarrierKernel_continuousAt (lambda : ℝ) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≠ 1) : ContinuousAt (symmetricBarrierKernel lambda) t := by
  have hp : ContinuousAt (fun x : ℝ => (1 + x) ^ (-lambda)) t :=
    (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by change 1 + t ≠ 0; linarith))
  rcases lt_or_gt_of_ne ht1 with ht1 | ht1
  · have hm : ContinuousAt (fun x : ℝ => (1 - x) ^ (-lambda)) t :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by change 1 - t ≠ 0; linarith))
    apply ((hp.add hm).sub (continuousAt_const (y := (2 : ℝ)))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ht1] with x hx
    simp [symmetricBarrierKernel, hx]
  · apply (hp.sub (continuousAt_const (y := (2 : ℝ)))).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht1] with x hx
    simp [symmetricBarrierKernel, not_lt.mpr hx.le]

theorem symmetricBarrierKernel_quadratic (lambda : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |symmetricBarrierKernel lambda t| ≤ K * t ^ 2 := by
  obtain ⟨K, hK, hb⟩ := power_barrier_quadratic_remainder lambda
  refine ⟨2 * K, by positivity, fun t ht ht1 => ?_⟩
  have hp := hb t (by rwa [abs_of_nonneg ht])
  have hm := hb (-t) (by simpa [abs_of_nonneg ht] using ht1)
  have heq : symmetricBarrierKernel lambda t =
      ((1 + t) ^ (-lambda) - 1 + lambda * t) +
      ((1 + -t) ^ (-lambda) - 1 + lambda * -t) := by
    simp only [symmetricBarrierKernel, if_pos (show t < 1 by linarith)]
    simp only [sub_eq_add_neg]
    ring
  rw [heq]
  calc
    _ ≤ |(1 + t) ^ (-lambda) - 1 + lambda * t| +
        |(1 + -t) ^ (-lambda) - 1 + lambda * -t| := abs_add_le _ _
    _ ≤ K * t ^ 2 + K * (-t) ^ 2 := add_le_add hp hm
    _ = _ := by ring

theorem symmetricBarrierKernel_far_bound {lambda t : ℝ}
    (hl : 0 ≤ lambda) (ht : 1 ≤ t) : |symmetricBarrierKernel lambda t| ≤ 2 := by
  have hpos := Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (-lambda)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : 1 ≤ 1 + t) (neg_nonpos.mpr hl)
  rw [symmetricBarrierKernel, if_neg (not_lt.mpr ht), add_zero]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem symmetricBarrierKernel_near_bound {lambda t : ℝ}
    (hl : 0 ≤ lambda) (ht : 0 ≤ t) (ht1 : t < 1) :
    |symmetricBarrierKernel lambda t| ≤ 3 + (1 - t) ^ (-lambda) := by
  have hpos := Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) (-lambda)
  have hm := Real.rpow_nonneg (by linarith : 0 ≤ 1 - t) (-lambda)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : 1 ≤ 1 + t) (neg_nonpos.mpr hl)
  rw [symmetricBarrierKernel, if_pos ht1]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem symmetricBarrierKernel_near_nonneg {lambda t : ℝ}
    (hl : 0 ≤ lambda) (ht : 0 ≤ t) (ht1 : t < 1) :
    0 ≤ symmetricBarrierKernel lambda t := by
  have hp : 0 < 1 + t := by linarith
  have hm : 0 < 1 - t := by linarith
  have hprod : 1 ≤ (1 + t) ^ (-lambda) * (1 - t) ^ (-lambda) := by
    rw [← Real.mul_rpow hp.le hm.le]
    apply Real.one_le_rpow_of_pos_of_le_one_of_nonpos
      (mul_pos hp hm) (by nlinarith) (neg_nonpos.mpr hl)
  have hpn := Real.rpow_nonneg hp.le (-lambda)
  have hmn := Real.rpow_nonneg hm.le (-lambda)
  rw [symmetricBarrierKernel, if_pos ht1]
  nlinarith [sq_nonneg ((1 + t) ^ (-lambda) - (1 - t) ^ (-lambda))]

theorem rpow_neg_exponent_interpolation {b lambda : ℝ} (hb : 0 < b)
    (hl : 0 ≤ lambda) (hlh : lambda ≤ 1 / 2) :
    b ^ (-lambda) ≤ (1 - 2 * lambda) + 2 * lambda * b ^ (-(1 / 2 : ℝ)) := by
  have h := (convexOn_rpow_left hb).2 (mem_univ (0 : ℝ)) (mem_univ (-(1 / 2 : ℝ)))
    (show 0 ≤ 1 - 2 * lambda by linarith) (show 0 ≤ 2 * lambda by linarith) (by ring)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one,
    show 2 * lambda * (-(1 / 2 : ℝ)) = -lambda by ring] using h

theorem symmetricBarrierKernel_interpolation {lambda t : ℝ}
    (hl : 0 ≤ lambda) (hlh : lambda ≤ 1 / 2) (ht : 0 ≤ t) :
    symmetricBarrierKernel lambda t ≤
      2 * lambda * symmetricBarrierKernel (1 / 2) t - (if t < 1 then 0 else 1 - 2 * lambda) := by
  have hp := rpow_neg_exponent_interpolation (by linarith : 0 < 1 + t) hl hlh
  by_cases ht1 : t < 1
  · have hm := rpow_neg_exponent_interpolation (by linarith : 0 < 1 - t) hl hlh
    simp only [symmetricBarrierKernel, if_pos ht1]
    linarith
  · simp only [symmetricBarrierKernel, if_neg ht1]
    linarith

theorem positive_barrier_difference_le {lambda t : ℝ}
    (hl : 0 ≤ lambda) (hl1 : lambda ≤ 1) (ht : 0 ≤ t) :
    |(1 + t) ^ (-lambda) - 1| ≤ lambda * t := by
  have hbase : 0 < 1 + t := by linarith
  have hpow := Real.one_le_rpow (by linarith : 1 ≤ 1 + t) hl
  have hbern := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ t) hl hl1
  have hp := Real.rpow_pos_of_pos hbase lambda
  have hi : (1 + t) ^ (-lambda) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hl)
  rw [abs_of_nonpos (sub_nonpos.mpr hi), Real.rpow_neg hbase.le]
  have hi2 : 1 - ((1 + t) ^ lambda)⁻¹ ≤ (1 + t) ^ lambda - 1 := by
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp
    nlinarith [sq_nonneg ((1 + t) ^ lambda - 1)]
  linarith

end CriticalFK.F10
