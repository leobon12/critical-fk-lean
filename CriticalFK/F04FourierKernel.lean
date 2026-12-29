import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.Tactic

/-! # The elementary Fourier integral underlying the Cauchy law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform

namespace CriticalFK.F04.FourierCalculation

def kernel (a b x : ℝ) : ℂ :=
  Complex.exp ((-a * |x| : ℝ) + (-b * x : ℝ) * Complex.I)

lemma kernel_left (a b : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kernel a b x = Complex.exp (((a : ℂ) - b * Complex.I) * x) := by
  unfold kernel
  rw [abs_of_nonpos hx]
  congr 1
  push_cast
  ring

lemma kernel_right (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    kernel a b x = Complex.exp (((-a : ℂ) - b * Complex.I) * x) := by
  unfold kernel
  rw [abs_of_nonneg hx]
  congr 1
  push_cast
  ring

lemma integrable_left {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (kernel a b) (Iic 0) := by
  apply (integrableOn_exp_mul_complex_Iic (a := (a : ℂ) - b * Complex.I)
    (by simpa using ha) 0).congr
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  exact (kernel_left a b hx).symm

lemma integrable_right {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (kernel a b) (Ioi 0) := by
  apply (integrableOn_exp_mul_complex_Ioi (a := (-a : ℂ) - b * Complex.I)
    (by simpa using neg_neg_of_pos ha) 0).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (kernel_right a b hx.le).symm

lemma integrable_kernel {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Integrable (kernel a b) := by
  have h := (integrable_left ha b).union (integrable_right ha b)
  simpa using h

lemma integral_kernel {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, kernel a b x = (2 * a / (a ^ 2 + b ^ 2) : ℝ) := by
  rw [← integral_add_compl measurableSet_Iic (integrable_kernel ha b)]
  rw [compl_Iic]
  have hl : ∫ x : ℝ in Iic 0, kernel a b x = 1 / ((a : ℂ) - b * Complex.I) := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun x hx => kernel_left a b hx)]
    simpa using integral_exp_mul_complex_Iic (a := (a : ℂ) - b * Complex.I)
      (by simpa using ha) 0
  have hr : ∫ x : ℝ in Ioi 0, kernel a b x = -1 / ((-a : ℂ) - b * Complex.I) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => kernel_right a b hx.le)]
    simpa using integral_exp_mul_complex_Ioi (a := (-a : ℂ) - b * Complex.I)
      (by simpa using neg_neg_of_pos ha) 0
  rw [hl, hr]
  have hleft : (a : ℂ) - b * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, sub_zero, Complex.zero_re] at this
    exact ha.ne' this
  have hright : (-a : ℂ) - b * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact ha.ne' this
  have hden : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    have h : a ^ 2 + b ^ 2 > 0 := by positivity
    exact_mod_cast h.ne'
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end CriticalFK.F04.FourierCalculation
