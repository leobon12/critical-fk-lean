import LQGMetric.Papers.DG.Lemma25Gauss

/-! P127: the lower tail of a circle average inside the unit disk (exponential moment). The variance is at most
`-log r`, because `log max(|y|, 1) = 0` on the circle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.P127

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H : ℝ → ℂ → Ω → ℝ}

theorem circle_cov {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ + r ≤ 1) : LQGDimension.gffCircleCov r z r z ≤ -Real.log r := by
  rw [LQGDimension.Osc37.gffCircleCov_formula hr, LQGDimension.Osc37.aAvg_self hr]
  have hb : LQGDimension.Osc37.betaAvg r z ≤ 0 := by
    refine Real.circleAverage_mono_on_of_le_circle (LQGDimension.Osc37.circleIntegrable_logMaxOne _ _) fun y hy => ?_
    rw [mem_sphere_iff_norm, abs_of_pos hr] at hy
    have hy1 : ‖y‖ ≤ 1 := by
      have := norm_add_le (y - z) z
      rw [sub_add_cancel] at this; linarith
    rw [max_eq_right hy1, Real.log_one]
  linarith

theorem circle_tail (hG : LQGDimension.IsGFFCircleAverage H P) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ + r ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) : P {ω | H r z ω ≤ a * Real.log r} ≤ ENNReal.ofReal (r ^ (a ^ 2 / 2)) := by
  have hX : AEMeasurable (H r z) P := ((LQGDimension.SegLaw.isGaussianProcess_slice hG hr).hasGaussianLaw_eval z).aemeasurable
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-a * H r z ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable (hX.const_mul (-a)))
  have hsub : {ω | H r z ω ≤ a * Real.log r} ⊆
      {ω | ENNReal.ofReal (Real.exp (-a * (a * Real.log r))) ≤ ENNReal.ofReal (Real.exp (-a * H r z ω))} := fun ω hω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have : H r z ω ≤ a * Real.log r := hω; nlinarith))
  refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div hf (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
  rw [LQGMetric.DG.lintegral_exp_circleAvg hG hr z (-a), ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub,
    Real.rpow_def_of_pos hr]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have := mul_le_mul_of_nonneg_right (circle_cov hr hz) (sq_nonneg a)
  nlinarith

end CriticalFK.P127
