import CriticalFK.F04CauchyKernelLimit
import CriticalFK.F04CauchySmallBall
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The Cauchy semigroup and its symmetric-difference generator. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

def cauchy (t : ℝ≥0) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, f (x + u) ∂cauchyMeasure 0 (cauchyTimeScale t)

def secondDifference (f : ℝ → ℝ) (x u : ℝ) : ℝ :=
  f (x + u) + f (x - u) - 2 * f x

lemma pdf_nonneg (t : ℝ≥0) (u : ℝ) : 0 ≤ cauchyPDFReal 0 (cauchyTimeScale t) u := by
  unfold cauchyPDFReal
  positivity

lemma integral_density {t : ℝ≥0} (ht : 0 < t) (f : ℝ → ℝ) :
    (∫ u, f u ∂cauchyMeasure 0 (cauchyTimeScale t)) =
      ∫ u, cauchyPDFReal 0 (cauchyTimeScale t) u * f u := by
  rw [cauchyMeasure_of_scale_ne_zero 0 (SmallBall.scale_ne_zero ht),
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF _ _)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    simp only [cauchyPDF, ENNReal.toReal_ofReal (pdf_nonneg t u), smul_eq_mul]

lemma integrable_pdf_mul (t : ℝ≥0) {f : ℝ → ℝ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ u, |f u| ≤ C) :
    Integrable (fun u => cauchyPDFReal 0 (cauchyTimeScale t) u * f u) :=
  (integrable_cauchyPDFReal 0).mul_bdd hm.aestronglyMeasurable
    (ae_of_all _ fun u => hC u)

lemma integral_pdf_reflect (t : ℝ≥0) (f : ℝ → ℝ) :
    (∫ u, cauchyPDFReal 0 (cauchyTimeScale t) u * f (-u)) =
      ∫ u, cauchyPDFReal 0 (cauchyTimeScale t) u * f u := by
  have h := integral_neg_eq_self (fun u => cauchyPDFReal 0 (cauchyTimeScale t) u * f u)
    (volume : Measure ℝ)
  simpa only [cauchy_density, neg_sq] using h

lemma secondDifference_bound {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x u : ℝ) :
    |secondDifference f x u| ≤ 4 * C := by
  unfold secondDifference
  calc
    |f (x + u) + f (x - u) - 2 * f x| ≤
        |f (x + u)| + |f (x - u)| + 2 * |f x| := by
      calc
        _ ≤ |f (x + u) + f (x - u)| + |2 * f x| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                    gcongr; exact abs_add_le _ _
    _ ≤ 4 * C := by linarith [hC (x + u), hC (x - u), hC x]

lemma integral_secondDifference {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x : ℝ) :
    (∫ u, cauchyPDFReal 0 (cauchyTimeScale t) u * secondDifference f x u) =
      2 * (cauchy t f x - f x) := by
  have hp : Integrable (fun u => cauchyPDFReal 0 (cauchyTimeScale t) u * f (x + u)) :=
    integrable_pdf_mul t (hm.comp (measurable_const.add measurable_id))
    (fun u => hC (x + u))
  have hn : Integrable (fun u => cauchyPDFReal 0 (cauchyTimeScale t) u * f (x - u)) :=
    integrable_pdf_mul t (hm.comp (measurable_const.sub measurable_id))
    (fun u => hC (x - u))
  have hc := (integrable_cauchyPDFReal 0 (γ := cauchyTimeScale t)).mul_const (2 * f x)
  have hpn : Integrable (fun u => cauchyPDFReal 0 (cauchyTimeScale t) u * f (x + u) +
      cauchyPDFReal 0 (cauchyTimeScale t) u * f (x - u)) := hp.add hn
  simp_rw [secondDifference, mul_sub, mul_add]
  rw [integral_sub hpn hc, integral_add hp hn,
    integral_mul_const, integral_cauchyPDFReal_eq_one 0 (SmallBall.scale_ne_zero ht)]
  have href := integral_pdf_reflect t (fun u => f (x + u))
  simp only [← sub_eq_add_neg] at href
  rw [href, cauchy, integral_density ht]
  ring

theorem difference_quotient {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x : ℝ) :
    (cauchy t f x - f x) / (t : ℝ) =
      ∫ u, secondDifference f x u /
        (4 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)) := by
  have he : (fun u => secondDifference f x u /
      (4 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2))) =
      fun u => (cauchyPDFReal 0 (cauchyTimeScale t) u * secondDifference f x u) /
        (2 * (t : ℝ)) := by
    funext u
    rw [cauchy_density]
    have ht' : (t : ℝ) ≠ 0 := ne_of_gt ht
    field_simp
    <;> ring
  rw [he, integral_div, integral_secondDifference ht hm hC]
  field_simp

theorem generator_limit {f : ℝ → ℝ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x : ℝ)
    (hI : Integrable (fun u => secondDifference f x u / (4 * u ^ 2))) :
    Tendsto (fun t : ℝ≥0 => (cauchy t f x - f x) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (∫ u, secondDifference f x u / (4 * u ^ 2))) := by
  have he : (fun u => secondDifference f x u / 2 / (2 * u ^ 2)) =
      (fun u => secondDifference f x u / (4 * u ^ 2)) := by
    funext u
    ring
  have h := KernelLimit.quotient_integral_limit (g := fun u => secondDifference f x u / 2)
    (he ▸ hI)
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [difference_quotient ht hm hC]
  congr 1
  funext u
  rw [div_div]
  congr 1
  ring

#print axioms generator_limit

end CriticalFK.F04.Semigroup
