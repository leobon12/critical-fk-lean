import CriticalFK.P31PoissonCharacteristic
import CriticalFK.P31SignedPowerIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levy_reflection (c r : ℝ) :
    (levyMeasure c r false).map (fun x => -x) = levyMeasure c r false := by
  rw [levyMeasure_split, positiveWeight_false, mul_one,
    Measure.map_add _ _ measurable_neg, Measure.map_map measurable_neg measurable_neg]
  simp only [Function.comp_def, neg_neg, Measure.map_id']
  exact add_comm _ _

lemma symmetric_phase_integral {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : μ.map (fun x => -x) = μ) (ξ : ℝ) :
    (∫ x, Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1 ∂μ) =
      -((∫ x, 1 - Real.cos (ξ * x) ∂μ : ℝ) : ℂ) := by
  have hi : Integrable (fun x => Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1) μ :=
    (integrable_phase (by fun_prop)).sub (integrable_const _)
  have hsin : Integrable (fun x => Real.sin (ξ * x)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _
  have hzero : (∫ x, Real.sin (ξ * x) ∂μ) = 0 := by
    have hm : AEStronglyMeasurable (fun x => Real.sin (ξ * x)) (μ.map (fun x => -x)) := by
      rw [hs]
      exact hsin.aestronglyMeasurable
    have h := integral_map measurable_neg.aemeasurable hm
    rw [hs] at h
    simp only [mul_neg, Real.sin_neg, integral_neg] at h
    linarith
  apply Complex.ext
  · have h := integral_re hi
    change (∫ x, (Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1).re ∂μ) =
      (∫ x, Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1 ∂μ).re at h
    rw [← h]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.neg_re, Complex.ofReal_re]
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  · have h := integral_im hi
    change (∫ x, (Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1).im ∂μ) =
      (∫ x, Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) - 1 ∂μ).im at h
    rw [← h]
    simpa only [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_ofReal_mul_I_im,
      Complex.neg_im, Complex.ofReal_im, neg_zero] using hzero

end CriticalFK.P31
