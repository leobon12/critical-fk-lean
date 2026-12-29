import CriticalFK.F10Definitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Quantitative strict negativity of the continuum barrier calculation. -/
noncomputable section
open MeasureTheory Set
namespace CriticalFK.F10

theorem paired_rpow_sub_two_nonneg {z : ℝ} (hz : 0 < z) (lambda : ℝ) :
    0 ≤ z ^ (-lambda) + z ^ lambda - 2 := by
  have hp := Real.rpow_pos_of_pos hz lambda
  rw [Real.rpow_neg hz.le]
  have hsq := sq_nonneg (z ^ lambda - 1)
  apply (mul_nonneg_iff_of_pos_right hp).mp
  field_simp
  nlinarith

theorem paired_rpow_sub_two_le {z lambda : ℝ} (hz : 0 < z)
    (hlambda : 0 ≤ lambda) (hlambda_half : lambda ≤ 1 / 2) :
    z ^ (-lambda) + z ^ lambda - 2 ≤
      (2 * lambda) * (z ^ (-(1 / 2 : ℝ)) + z ^ (1 / 2 : ℝ) - 2) := by
  have hc := convexOn_rpow_left hz
  have hp := hc.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
    (show 0 ≤ 1 - 2 * lambda by linarith) (show 0 ≤ 2 * lambda by linarith) (by ring)
  have hn := hc.2 (mem_univ (0 : ℝ)) (mem_univ (-(1 / 2 : ℝ)))
    (show 0 ≤ 1 - 2 * lambda by linarith) (show 0 ≤ 2 * lambda by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.rpow_zero, mul_one] at hp hn
  have heq : 2 * lambda * (1 / 2) = lambda := by ring
  have heq' : 2 * lambda * (-(1 / 2)) = -lambda := by ring
  rw [heq] at hp
  rw [heq'] at hn
  linarith

def transformedBarrierKernel (lambda u : ℝ) : ℝ :=
  2 * u * ((u ^ 2) ^ (-lambda) + (u ^ 2) ^ lambda - 2) / (1 - u ^ 2) ^ 2

def halfBarrierKernel (u : ℝ) : ℝ := 2 / (1 + u) ^ 2

theorem transformedBarrierKernel_half {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    transformedBarrierKernel (1 / 2) u = halfBarrierKernel u := by
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu1' : 1 - u ^ 2 ≠ 0 := by nlinarith
  have hup : 1 + u ≠ 0 := by linarith
  have hs : (u ^ 2) ^ (1 / 2 : ℝ) = u := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu.le]
  unfold transformedBarrierKernel halfBarrierKernel
  rw [Real.rpow_neg (sq_nonneg u), hs]
  field_simp
  ring

theorem transformedBarrierKernel_bounds {lambda u : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_half : lambda ≤ 1 / 2)
    (hu : 0 < u) (hu1 : u < 1) :
    0 ≤ transformedBarrierKernel lambda u ∧
      transformedBarrierKernel lambda u ≤ 2 * lambda * halfBarrierKernel u := by
  have hz : 0 < u ^ 2 := sq_pos_of_pos hu
  constructor
  · exact div_nonneg (mul_nonneg (by positivity)
      (paired_rpow_sub_two_nonneg hz lambda)) (sq_nonneg _)
  · calc
      _ ≤ 2 * u * ((2 * lambda) *
          ((u ^ 2) ^ (-(1 / 2 : ℝ)) + (u ^ 2) ^ (1 / 2 : ℝ) - 2)) /
          (1 - u ^ 2) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left
          (paired_rpow_sub_two_le hz hlambda hlambda_half) (by positivity)
      _ = 2 * lambda * transformedBarrierKernel (1 / 2) u := by
        unfold transformedBarrierKernel
        ring
      _ = _ := by rw [transformedBarrierKernel_half hu hu1]

theorem halfBarrierKernel_intervalIntegrable :
    IntervalIntegrable halfBarrierKernel volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
    ((continuousOn_const.add continuousOn_id).pow 2)
  intro u hu
  have hu0 : 0 ≤ u := by simpa using hu.1
  exact pow_ne_zero _ (by change 1 + u ≠ 0; linarith)

theorem halfBarrierKernel_integral : (∫ u in (0 : ℝ)..1, halfBarrierKernel u) = 1 := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => -2 * (1 + u)⁻¹) (halfBarrierKernel u) u := by
    intro u hu
    have hu0 : 0 ≤ u := by simpa using hu.1
    have hne : 1 + u ≠ 0 := by linarith
    simpa [halfBarrierKernel, div_eq_mul_inv] using
      (((hasDerivAt_id u).const_add 1).inv hne).const_mul (-2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd halfBarrierKernel_intervalIntegrable]
  norm_num

theorem transformedBarrierKernel_measurable (lambda : ℝ) :
    Measurable (transformedBarrierKernel lambda) := by
  unfold transformedBarrierKernel
  fun_prop

theorem transformedBarrierKernel_intervalIntegrable {lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_half : lambda ≤ 1 / 2) :
    IntervalIntegrable (transformedBarrierKernel lambda) volume 0 1 := by
  apply IntervalIntegrable.mono_fun'
    (halfBarrierKernel_intervalIntegrable.const_mul (2 * lambda))
    (transformedBarrierKernel_measurable lambda).aestronglyMeasurable
  have hone : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hone]
    with u hu hne
  have hu0 : 0 < u := by simpa using hu.1
  have hu1 : u < 1 := lt_of_le_of_ne (by simpa using hu.2) hne
  rw [Real.norm_eq_abs, abs_of_nonneg (transformedBarrierKernel_bounds hlambda hlambda_half hu0 hu1).1]
  exact (transformedBarrierKernel_bounds hlambda hlambda_half hu0 hu1).2

theorem transformedBarrierKernel_integral_le {lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_half : lambda ≤ 1 / 2) :
    (∫ u in (0 : ℝ)..1, transformedBarrierKernel lambda u) ≤ 2 * lambda := by
  calc
    _ ≤ ∫ u in (0 : ℝ)..1, 2 * lambda * halfBarrierKernel u := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
        (transformedBarrierKernel_intervalIntegrable hlambda hlambda_half)
        (halfBarrierKernel_intervalIntegrable.const_mul (2 * lambda))
      intro u hu
      exact (transformedBarrierKernel_bounds hlambda hlambda_half hu.1 hu.2).2
    _ = _ := by rw [intervalIntegral.integral_const_mul, halfBarrierKernel_integral, mul_one]

theorem continuum_barrier_strict_negative {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda_half : lambda < 1 / 2) :
    -1 + (∫ u in (0 : ℝ)..1, transformedBarrierKernel lambda u) < 0 := by
  have h := transformedBarrierKernel_integral_le hlambda.le hlambda_half.le
  linarith

def barrierIntegralKernel (lambda z : ℝ) : ℝ :=
  (z ^ (-lambda) + z ^ lambda - 2) / (1 - z) ^ 2

theorem barrierIntegral_square_substitution (lambda : ℝ) :
    (∫ z in (0 : ℝ)..1, barrierIntegralKernel lambda z) =
      ∫ u in (0 : ℝ)..1, transformedBarrierKernel lambda u := by
  have hd : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
    intro u _
    convert! (hasDerivAt_id u).pow 2 using 1 <;> simp
  have hp : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ 2 * u := by
    intro u hu
    have : 0 < u := by simpa using hu.1
    positivity
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := fun u : ℝ => u ^ 2) (g := barrierIntegralKernel lambda)
    (continuousOn_id.pow 2) hd hp
  simp only [zero_pow (by omega : 2 ≠ 0), one_pow] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [barrierIntegralKernel, transformedBarrierKernel, Function.comp_def]
  ring

theorem barrierIntegral_intervalIntegrable {lambda : ℝ}
    (hlambda : 0 ≤ lambda) (hlambda_half : lambda ≤ 1 / 2) :
    IntervalIntegrable (barrierIntegralKernel lambda) volume 0 1 := by
  have hd : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
      HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by
    intro u _
    convert! (hasDerivAt_id u).pow 2 using 1 <;> simp
  have hp : ∀ u ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ 2 * u := by
    intro u hu
    have : 0 < u := by simpa using hu.1
    positivity
  have h := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := fun u : ℝ => u ^ 2) (g := barrierIntegralKernel lambda)
    (continuousOn_id.pow 2) hd hp
  simp only [zero_pow (by omega : 2 ≠ 0), one_pow] at h
  apply h.mp
  have heq : (fun u : ℝ => (barrierIntegralKernel lambda ∘ (fun u => u ^ 2)) u * (2 * u)) =
      transformedBarrierKernel lambda := by
    funext u
    simp only [barrierIntegralKernel, transformedBarrierKernel, Function.comp_def]
    ring
  rw [heq]
  exact transformedBarrierKernel_intervalIntegrable hlambda hlambda_half

/-- The right side of (11.11), including its strict sign and an explicit gap. -/
theorem barrierIntegral_strict_negative {lambda : ℝ}
    (hlambda : 0 < lambda) (hlambda_half : lambda < 1 / 2) :
    -1 + (∫ z in (0 : ℝ)..1, barrierIntegralKernel lambda z) ≤ -1 + 2 * lambda ∧
      -1 + (∫ z in (0 : ℝ)..1, barrierIntegralKernel lambda z) < 0 := by
  rw [barrierIntegral_square_substitution]
  constructor
  · have h := transformedBarrierKernel_integral_le hlambda.le hlambda_half.le
    linarith
  · exact continuum_barrier_strict_negative hlambda hlambda_half

end CriticalFK.F10
