import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! P348: real Gaussian variables: division of laws, the critical tilt, the sharp tail. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace CriticalFK.P348

theorem charFun_gauss_ne (v : ℝ≥0) (t : ℝ) : charFun (gaussianReal 0 v) t ≠ 0 := by
  rw [charFun_gaussianReal]; exact Complex.exp_ne_zero _

/-- The law of one summand, from the laws of the sum and of the other summand. -/
theorem gauss_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Ω → ℝ} (mA : Measurable A)
    (mB : Measurable B) (h : IndepFun A B P) {T v : ℝ≥0} (hB : P.map B = gaussianReal 0 v)
    (hS : P.map (A + B) = gaussianReal 0 (T + v)) : P.map A = gaussianReal 0 T := by
  have : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff mA.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h1 := congrFun (h.charFun_map_add_eq_mul mA.aemeasurable mB.aemeasurable) t
  rw [hS, hB, Pi.mul_apply] at h1
  refine mul_right_cancel₀ (charFun_gauss_ne v t) (h1.symm.trans ?_)
  rw [charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- **The critical tilt.** Under the tilted law the increment 2T - x is centered with variance T. -/
theorem gauss_tilt {T : ℝ≥0} (hT : T ≠ 0) :
    ((gaussianReal 0 T).withDensity fun x => ENNReal.ofReal (Real.exp (2 * x - 2 * T))).map (fun x : ℝ => 2 * (T : ℝ) - x) = gaussianReal 0 T := by
  have h1 : ((gaussianReal 0 T).withDensity fun x => ENNReal.ofReal (Real.exp (2 * x - 2 * T))) = gaussianReal (2 * T) T := by
    rw [gaussianReal_of_var_ne_zero _ hT, gaussianReal_of_var_ne_zero _ hT,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    congr 1
    funext x
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    rw [gaussianPDFReal, gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT
    field_simp; ring
  rw [h1, gaussianReal_map_const_sub, sub_self]

theorem gauss_exp (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂gaussianReal 0 v = ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal t) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  rw [mgf] at h
  simp only [id, zero_mul, zero_add] at h
  rw [h]

theorem gauss_abs (v : ℝ≥0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * |x|)) ∂gaussianReal 0 v ≤ 2 * ENNReal.ofReal (Real.exp (v * t ^ 2 / 2)) := by
  have h : ∀ x : ℝ, ENNReal.ofReal (Real.exp (t * |x|)) ≤ ENNReal.ofReal (Real.exp (t * x)) + ENNReal.ofReal (Real.exp (-t * x)) := by
    intro x
    rcases abs_choice x with h | h
    · rw [h]; exact le_self_add
    · rw [h, show t * -x = -t * x by ring]; exact le_add_self
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_left (by fun_prop), gauss_exp, gauss_exp, neg_sq, two_mul]

/-- Chernoff at rate one. -/
theorem gauss_low (v : ℝ≥0) (L : ℝ) : gaussianReal 0 v {x | L ≤ -x} ≤ ENNReal.ofReal (Real.exp (v / 2 - L)) := by
  have h2 : {x : ℝ | L ≤ -x} ⊆ {x | ENNReal.ofReal (Real.exp L) ≤ ENNReal.ofReal (Real.exp (-1 * x))} := fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by have : L ≤ -x := hx; linarith))
  refine (measure_mono h2).trans ?_
  refine (meas_ge_le_lintegral_div (by fun_prop) (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_
  rw [gauss_exp, ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- **The sharp tail**, for all variances at most S. -/
theorem gauss_tail {v : ℝ≥0} {S L : ℝ} (hv : (v : ℝ) ≤ S) (hL : 0 < L) :
    gaussianReal 0 v {x | L < x} ≤ ENNReal.ofReal (√S / L * Real.exp (-(L ^ 2 / (2 * S)))) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · have : (0 : ℝ) ∉ Ioi L := fun h => absurd h (not_lt.2 hL.le)
    change gaussianReal 0 0 (Ioi L) ≤ _
    rw [gaussianReal_zero_var, Measure.dirac_apply' _ measurableSet_Ioi, indicator_of_notMem this]
    exact zero_le
  have hvp : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv0
  have hS : 0 < S := hvp.trans_le hv
  have ha : -(L / v) < 0 := neg_neg_of_pos (by positivity)
  have hb : ∀ x : ℝ, gaussianPDFReal 0 v x ≤ (√v)⁻¹ * Real.exp (L ^ 2 / (2 * v)) * Real.exp (-(L / v) * x) := fun x => by
    rw [gaussianPDFReal, mul_assoc (√(v : ℝ))⁻¹, ← Real.exp_add]
    refine mul_le_mul ?_ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    · refine inv_anti₀ (by positivity) (Real.sqrt_le_sqrt ?_)
      have := Real.two_le_pi; nlinarith
    · rw [sub_zero]
      have e : L ^ 2 / (2 * v) + -(L / v) * x - -x ^ 2 / (2 * v) = (x - L) ^ 2 / (2 * v) := by field_simp; ring
      have : 0 ≤ (x - L) ^ 2 / (2 * (v : ℝ)) := by positivity
      linarith
  have hi : IntegrableOn (fun x => (√v)⁻¹ * Real.exp (L ^ 2 / (2 * v)) * Real.exp (-(L / v) * x)) (Ioi L) :=
    (integrableOn_exp_mul_Ioi ha L).const_mul _
  have h1 : gaussianReal 0 v (Ioi L) ≤ ENNReal.ofReal (√v / L * Real.exp (-(L ^ 2 / (2 * v)))) := by
    rw [gaussianReal_apply _ hv0]
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hb x)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi ha]
    have e2 : Real.exp (-(L ^ 2 / (2 * v))) = Real.exp (L ^ 2 / (2 * v)) * Real.exp (-(L / v) * L) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [e2]
    have e3 : (√(v : ℝ)) ^ 2 = v := Real.sq_sqrt hvp.le
    have e4 : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 hvp).ne'
    have e5 : (v : ℝ) = √(v : ℝ) * √(v : ℝ) := by rw [← sq]; exact e3.symm
    rw [neg_div_neg_eq, div_div_eq_mul_div]
    field_simp
    nlinarith [e3]
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul ?_ (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity)
  · exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hv) hL.le
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

end CriticalFK.P348
