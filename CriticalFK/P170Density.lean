import CriticalFK.P170Bridge
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! P170: the planar heat kernel and the cut of a bridge in density form. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.S24N5A
open scoped ENNReal NNReal
namespace CriticalFK.P170

/-- The planar heat kernel at time `t`. -/
def gd (t : ℝ) (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * Real.pi * t) * Real.exp (-(‖z‖ ^ 2 / (2 * t))))

theorem measurable_gd : Measurable fun p : ℝ × ℂ => gd p.1 p.2 := by unfold gd; fun_prop

theorem gd_neg (t : ℝ) (z : ℂ) : gd t (-z) = gd t z := by simp [gd]
theorem gd_comm (t : ℝ) (z w : ℂ) : gd t (z - w) = gd t (w - z) := by rw [← gd_neg, neg_sub]
theorem gd_zero (t : ℝ) : gd t 0 = ENNReal.ofReal (1 / (2 * Real.pi * t)) := by simp [gd]

theorem lint_gauss {v : ℝ≥0} (hv : 0 < v) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂planarGaussian v = ∫⁻ z, gd v z * f z := by
  have hv' : v ≠ 0 := hv.ne'
  have hvr : (0 : ℝ) < v := hv
  have hfe : Measurable fun p : ℝ × ℝ => f (Complex.measurableEquivRealProd.symm p) :=
    hf.comp (MeasurableEquiv.measurable _)
  have m1 : Measurable (gaussianPDF 0 v) := measurable_gaussianPDF 0 v
  have key (p : ℝ × ℝ) : gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2 =
      gd v (Complex.measurableEquivRealProd.symm p) := by
    have e : ‖Complex.measurableEquivRealProd.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.measurableEquivRealProd, Complex.equivRealProd]; ring
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gd, e]
    congr 1
    simp only [gaussianPDFReal, sub_zero]
    have hs : Real.sqrt (2 * Real.pi * v) * Real.sqrt (2 * Real.pi * v) = 2 * Real.pi * v :=
      Real.mul_self_sqrt (by positivity)
    rw [mul_mul_mul_comm, ← mul_inv, hs, ← Real.exp_add, one_div]
    congr 2; ring
  rw [planarGaussian, lintegral_map hf (MeasurableEquiv.measurable _), gaussianReal_of_var_ne_zero _ hv',
    prod_withDensity m1 m1, lintegral_withDensity_eq_lintegral_mul (f := fun p : ℝ × ℝ =>
      gaussianPDF 0 v p.1 * gaussianPDF 0 v p.2) _
      ((m1.comp measurable_fst).mul (m1.comp measurable_snd)) hfe]
  have mr : Measurable fun z => gd v z * f z := (measurable_gd.comp (measurable_const.prodMk measurable_id)).mul hf
  refine Eq.trans ?_ ((Complex.volume_preserving_equiv_real_prod.symm).lintegral_comp mr)
  refine lintegral_congr fun p => ?_
  simp only [Pi.mul_apply, key]

/-- The algebra of the Gaussian densities at the cut. -/
theorem gd_cut {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℂ) :
    gd (b + c) 0 * gd (b * c / (b + c)) z = gd b z * gd c z := by
  have hp := Real.pi_pos
  rw [gd, gd, gd, gd, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e : Real.exp (-(‖z‖ ^ 2 / (2 * b))) * Real.exp (-(‖z‖ ^ 2 / (2 * c))) =
      Real.exp (-(‖z‖ ^ 2 / (2 * (b * c / (b + c))))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [mul_mul_mul_comm (1 / (2 * Real.pi * b)), e]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, mul_one]
  field_simp

/-- **The cut of a loop, with densities.** -/
theorem cut_density {b c : ℝ≥0} (hb : 0 < b) (hc : 0 < c) (z : ℂ) {G : PathC × PathC → ℝ≥0∞}
    (hG : Measurable G) :
    gd (b + c) 0 * ∫⁻ w, G (stopC b (br z z (b + c) w), shiftC b (br z z (b + c) w)) ∂wienerC =
      ∫⁻ u, gd b (u - z) * gd c (z - u) *
        ∫⁻ w, ∫⁻ w', G (br z u b w, br u z c w') ∂wienerC ∂wienerC := by
  have hbc : 0 < b * c / (b + c) := div_pos (mul_pos hb hc) (add_pos hb hc)
  have m1 : Measurable fun q : (ℂ × PathC) × PathC => G (br z q.1.1 b q.1.2, br q.1.1 z c q.2) :=
    hG.comp ((measurable_br measurable_const (by fun_prop) measurable_const (by fun_prop)).prodMk
      (measurable_br (by fun_prop) measurable_const measurable_const (by fun_prop)))
  have mI : Measurable fun u => ∫⁻ w, ∫⁻ w', G (br z u b w, br u z c w') ∂wienerC ∂wienerC :=
    Measurable.lintegral_prod_right' (f := fun q : ℂ × PathC =>
      ∫⁻ w', G (br z q.1 b q.2, br q.1 z c w') ∂wienerC) m1.lintegral_prod_right'
  have mg (t : ℝ) : Measurable (gd t) := measurable_gd.comp (measurable_const.prodMk measurable_id)
  let I : ℂ → ℝ≥0∞ := fun u => ∫⁻ w, ∫⁻ w', G (br z u b w, br u z c w') ∂wienerC ∂wienerC
  have mI2 : Measurable fun v => I (z + v) := mI.comp (measurable_const_add z)
  rw [cut_bridge hb hc z hG]
  refine (congrArg (gd (b + c) 0 * ·) (lint_gauss hbc mI2)).trans ?_
  beta_reduce
  rw [← lintegral_const_mul (f := fun v => gd ((b * c / (b + c) : ℝ≥0) : ℝ) v * I (z + v)) _ ((mg _).mul mI2)]
  rw [← lintegral_add_left_eq_self (μ := (volume : Measure ℂ)) (fun u => gd b (u - z) * gd c (z - u) *
        ∫⁻ w, ∫⁻ w', G (br z u b w, br u z c w') ∂wienerC ∂wienerC) z]
  refine lintegral_congr fun v => ?_
  have e1 : z + v - z = v := by ring
  have e2 : z - (z + v) = -v := by ring
  have e3 := gd_cut (b := b) (c := c) hb hc v
  rw [e1, e2, gd_neg, ← e3, mul_assoc]
  push_cast
  rfl

end CriticalFK.P170
