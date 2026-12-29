import CriticalFK.P06OscillationDefinitions
import LQGDimension.LFPP.OscillationAux

/-! The variance and endpoint-tilt mean estimates from the logarithmic kernel. -/
noncomputable section
open MeasureTheory PositiveQMetric HigherDimLFPP Set Metric Real
open scoped RealInnerProductSpace

namespace CriticalFK.P06
open LQGDimension.Osc37

def circleIncrementVector (κ : Rd 2 → ℝ) (r : ℝ) (x z : ℂ) : WhiteNoiseIndex 2 :=
  Real.sqrt 2 • (circVec κ r (x + (r : ℂ) * z) - circVec κ r x)

theorem circleIncrementVector_zero (κ : Rd 2 → ℝ) (r : ℝ) (x : ℂ) :
    circleIncrementVector κ r x 0 = 0 := by simp [circleIncrementVector]

theorem scaled_center_dist {r : ℝ} (hr : 0 < r) (x z w : ℂ) :
    ‖(x + (r : ℂ) * z) - (x + (r : ℂ) * w)‖ = r * ‖z - w‖ := by
  rw [show (x + (r : ℂ) * z) - (x + (r : ℂ) * w) = (r : ℂ) * (z - w) by ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]

theorem circleIncrementVector_incr {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {r : ℝ} (hr : 0 < r) (x z w : ℂ) :
    ‖circleIncrementVector κ r x z - circleIncrementVector κ r x w‖ ^ 2 ≤
      4 * ‖z - w‖ := by
  have h := norm_circVec_sub_sq_le hκ hr (x + (r : ℂ) * z) (x + (r : ℂ) * w)
  rw [scaled_center_dist hr] at h
  have he : 2 * (r * ‖z - w‖) / r = 2 * ‖z - w‖ := by field_simp
  rw [he] at h
  simp only [circleIncrementVector, ← smul_sub, sub_sub_sub_cancel_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

theorem betaAvg_eq_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ + r ≤ 1) :
    betaAvg r z = 0 := by
  apply circleAverage_const_on_circle
  intro y hy
  rw [mem_sphere_iff_norm, abs_of_pos hr] at hy
  have hnorm : ‖y‖ ≤ 1 := by
    have h := norm_add_le (y - z) z
    rw [sub_add_cancel, hy] at h
    linarith
  rw [max_eq_right hnorm, Real.log_one]

theorem circleIncrementVector_tilt_mean {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {r A : ℝ} (hr : 0 < r) (hA : 0 < A) {x z : ℂ}
    (hx : ‖x‖ + (A + 1) * r ≤ 1) (hz : ‖z‖ ≤ A) :
    |⟪circleIncrementVector κ r x z, Real.sqrt 2 • circVec κ r x⟫| ≤ 2 * A := by
  have hx' : ‖x‖ + r ≤ 1 := by nlinarith
  have hz' : ‖x + (r : ℂ) * z‖ + r ≤ 1 := by
    have hn := norm_add_le x ((r : ℂ) * z)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hn
    nlinarith
  have hdist : ‖(x + (r : ℂ) * z) - x‖ = r * ‖z‖ := by
    simpa using scaled_center_dist hr x z 0
  have heq : ⟪circleIncrementVector κ r x z, Real.sqrt 2 • circVec κ r x⟫ =
      -2 * aAvg r (x + (r : ℂ) * z) x := by
    simp only [circleIncrementVector, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_circVec hκ hr hr,
      gffCircleCov_formula hr, betaAvg_eq_zero hr hx', betaAvg_eq_zero hr hz',
      aAvg_self hr]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  rw [heq, abs_mul, abs_of_nonneg (aAvg_nonneg _ _ _)]
  norm_num
  have hb := aAvg_le hr (x + (r : ℂ) * z) x
  rw [hdist, mul_div_cancel_left₀ _ hr.ne'] at hb
  linarith

end CriticalFK.P06
