import CriticalFK.F04CauchyCharacteristic
import CriticalFK.P31PoissonCharacteristic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma cauchy_cos_integral (ε : ℝ≥0) (ξ : ℝ) :
    (∫ x, Real.cos (ξ * x) ∂cauchyMeasure 0 ε) = Real.exp (-(ε : ℝ) * |ξ|) := by
  have h := congrArg Complex.re (CriticalFK.F04.cauchy_characteristic ε ξ)
  rw [charFun_apply_real] at h
  simp only [← Complex.ofReal_mul] at h
  have hR := integral_re (integrable_phase (P := cauchyMeasure 0 ε)
    (f := fun x : ℝ => ξ * x) (by fun_prop))
  change (∫ x, (Complex.exp ((ξ * x : ℝ) * Complex.I)).re ∂cauchyMeasure 0 ε) =
    (∫ x, Complex.exp ((ξ * x : ℝ) * Complex.I) ∂cauchyMeasure 0 ε).re at hR
  rw [← hR] at h
  simpa only [Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, Complex.ofReal_re, neg_mul] using h

lemma regularized_cos_integrable {ε : ℝ≥0} (hε : 0 < ε) (ξ : ℝ) :
    Integrable (fun x : ℝ => (1 - Real.cos (ξ * x)) / (x ^ 2 + (ε : ℝ) ^ 2)) := by
  have hpdf := (integrable_cauchyPDFReal (0 : ℝ) (γ := ε)).const_mul
    (2 * Real.pi / (ε : ℝ))
  apply hpdf.mono' (show AEStronglyMeasurable _ volume from
    (show Measurable (fun x : ℝ => (1 - Real.cos (ξ * x)) / (x ^ 2 + (ε : ℝ) ^ 2)) by fun_prop).aestronglyMeasurable)
  filter_upwards [] with x
  have hd : 0 < x ^ 2 + (ε : ℝ) ^ 2 := by positivity
  have hc : 0 ≤ 1 - Real.cos (ξ * x) := sub_nonneg.mpr (Real.cos_le_one _)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hd.le)]
  have he : 2 * Real.pi / (ε : ℝ) * cauchyPDFReal 0 ε x =
      2 / (x ^ 2 + (ε : ℝ) ^ 2) := by
    unfold cauchyPDFReal
    rw [sub_zero]
    field_simp
  rw [he]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith [Real.neg_one_le_cos (ξ * x)]

lemma regularized_cos_integral {ε : ℝ≥0} (hε : 0 < ε) (ξ : ℝ) :
    (∫ x : ℝ, (1 - Real.cos (ξ * x)) / (x ^ 2 + (ε : ℝ) ^ 2)) =
      Real.pi * (1 - Real.exp (-(ε : ℝ) * |ξ|)) / (ε : ℝ) := by
  have hcos : Integrable (fun x => Real.cos (ξ * x)) (cauchyMeasure 0 ε) := by
    apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
    exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (ξ * x)
  have h : (∫ x, 1 - Real.cos (ξ * x) ∂cauchyMeasure 0 ε) =
      1 - Real.exp (-(ε : ℝ) * |ξ|) := by
    rw [integral_sub (integrable_const _) hcos, integral_const, probReal_univ, one_smul,
      cauchy_cos_integral]
  rw [cauchyMeasure_of_scale_ne_zero 0 hε.ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 ε)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  have he : (fun x : ℝ => (cauchyPDF 0 ε x).toReal • (1 - Real.cos (ξ * x))) =
      fun x => ((ε : ℝ) / Real.pi) * ((1 - Real.cos (ξ * x)) / (x ^ 2 + (ε : ℝ) ^ 2)) := by
    funext x
    rw [cauchyPDF, ENNReal.toReal_ofReal (cauchyPDF_pos 0 hε.ne' x).le]
    simp only [cauchyPDFReal, sub_zero, smul_eq_mul, div_eq_mul_inv]
    ring
  rw [he, integral_const_mul] at h
  have hεr : (ε : ℝ) ≠ 0 := ne_of_gt hε
  field_simp at h ⊢
  nlinarith [h]

end CriticalFK.P31
