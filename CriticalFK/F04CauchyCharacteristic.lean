import CriticalFK.F04FourierKernel
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Characteristic function of the symmetric Cauchy distribution.

The Fourier transform of a two-sided exponential is computed by two elementary
half-line integrals; Fourier inversion then gives the Cauchy characteristic
function. This also fixes the scale of the subordinated Brownian process.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped FourierTransform NNReal ENNReal

namespace CriticalFK.F04.FourierCalculation

def decay (γ : ℝ≥0) (x : ℝ) : ℂ :=
  Complex.exp (-((2 * Real.pi * γ * |x| : ℝ) : ℂ))

lemma integrable_decay {γ : ℝ≥0} (hγ : 0 < γ) : Integrable (decay γ) := by
  have he : decay γ = kernel (2 * Real.pi * γ) 0 := by
    funext x
    simp [kernel, decay]
  rw [he]
  exact integrable_kernel (by positivity : 0 < 2 * Real.pi * (γ : ℝ)) 0

lemma fourier_decay {γ : ℝ≥0} (hγ : 0 < γ) (w : ℝ) :
    𝓕 (decay γ) w = (cauchyPDFReal 0 γ w : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun x : ℝ =>
      Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • decay γ x) =
      kernel (2 * Real.pi * γ) (2 * Real.pi * w) := by
    funext x
    simp only [decay, kernel, smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, integral_kernel (by positivity)]
  congr 1
  unfold cauchyPDFReal
  have hd : w ^ 2 + (γ : ℝ) ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have heq : (2 * Real.pi * (γ : ℝ)) ^ 2 + (2 * Real.pi * w) ^ 2 =
      4 * Real.pi ^ 2 * (w ^ 2 + (γ : ℝ) ^ 2) := by ring
  rw [heq, sub_zero]
  field_simp
  ring

lemma inverse_density {γ : ℝ≥0} (hγ : 0 < γ) (w : ℝ) :
    𝓕⁻ (fun x => (cauchyPDFReal 0 γ x : ℂ)) w = decay γ w := by
  have he : 𝓕 (decay γ) = fun x => (cauchyPDFReal 0 γ x : ℂ) := funext (fourier_decay hγ)
  rw [← he]
  apply (integrable_decay hγ).fourierInv_fourier_eq
  · rw [he]
    exact (integrable_cauchyPDFReal 0).ofReal
  · unfold decay
    fun_prop

end CriticalFK.F04.FourierCalculation

namespace CriticalFK.F04

theorem cauchy_characteristic (γ : ℝ≥0) (u : ℝ) :
    charFun (cauchyMeasure 0 γ) u = Complex.exp (-((γ * |u| : ℝ) : ℂ)) := by
  by_cases hγ : γ = 0
  · subst γ
    simp [cauchyMeasure_zero_scale, charFun_apply_real]
  have hγp : 0 < γ := pos_iff_ne_zero.mpr hγ
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 hγ,
    integral_withDensity_eq_integral_toReal_smul (measurable_cauchyPDF 0 γ)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x : ℝ => (cauchyPDF 0 γ x).toReal •
      Complex.exp ((u : ℂ) * x * Complex.I)) =
      (fun x : ℝ => Complex.exp (↑(2 * Real.pi * inner ℝ x (u / (2 * Real.pi))) *
        Complex.I) • (cauchyPDFReal 0 γ x : ℂ)) := by
    funext x
    rw [cauchyPDF, ENNReal.toReal_ofReal (show 0 ≤ cauchyPDFReal 0 γ x by
      unfold cauchyPDFReal; positivity)]
    simp only [Complex.real_smul, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_comm (cauchyPDFReal 0 γ x : ℂ)]
    congr 2
    push_cast
    field_simp
  rw [he, ← Real.fourierInv_eq', FourierCalculation.inverse_density hγp]
  unfold FourierCalculation.decay
  congr 2
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  field_simp

#print axioms cauchy_characteristic

end CriticalFK.F04
