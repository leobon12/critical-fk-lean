import CriticalFK.P209Star

/-! P209: a unit variable whose mean is that of a Gaussian character with small variance is close
in mean square to the character of the mean. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P209

theorem char_split (d v : ℝ) : charGaussian d v = cis d * ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  rw [charGaussian, cis, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem norm_sub_cis_sq (x d : ℝ) :
    ‖cis x - cis d‖ ^ 2 = 2 - 2 * (cis x * starRingEnd ℂ (cis d)).re := by
  have h : ∀ y : ℝ, (cis y).re ^ 2 + (cis y).im ^ 2 = 1 := fun y => by
    unfold cis
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact Real.cos_sq_add_sin_sq y
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [h x, h d]

theorem l2_bound {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {Z : X → ℂ}
    {G : X → ℝ} {d ε : ℝ} (hZm : AEStronglyMeasurable Z ν) (hZ : ∀ᵐ x ∂ν, ∃ u, Z x = cis u)
    (hGm : AEMeasurable G ν) (hG : ∀ᵐ x ∂ν, 0 ≤ G x ∧ G x ≤ ε)
    (hI : ∫ x, Z x ∂ν = cis d * ((∫ x, Real.exp (-(G x / 2)) ∂ν : ℝ) : ℂ)) :
    ∫⁻ x, ENNReal.ofReal (‖Z x - cis d‖ ^ 2) ∂ν ≤ ENNReal.ofReal ε * ν univ := by
  have hZi : Integrable Z ν := Integrable.of_bound hZm 1
    (hZ.mono fun x ⟨u, hu⟩ => by rw [hu, norm_cis])
  have hei : Integrable (fun x => Real.exp (-(G x / 2))) ν :=
    Integrable.of_bound (Real.measurable_exp.comp_aemeasurable
      (hGm.div_const 2).neg).aestronglyMeasurable 1 (hG.mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.2 (by linarith [hx.1]))
  have hDi : Integrable (fun x => ‖Z x - cis d‖ ^ 2) ν :=
    Integrable.of_bound ((hZm.sub aestronglyMeasurable_const).norm.pow 2) 4
      (hZ.mono fun x ⟨u, hu⟩ => by
        rw [Real.norm_of_nonneg (by positivity), hu]
        have h1 := norm_sub_le (cis u) (cis d)
        rw [norm_cis, norm_cis] at h1
        nlinarith [norm_nonneg (cis u - cis d)])
  have hci : Integrable (fun x => Z x * starRingEnd ℂ (cis d)) ν := hZi.mul_const _
  have hri : Integrable (fun x => (Z x * starRingEnd ℂ (cis d)).re) ν := hci.re
  have h1 : ∫ x, ‖Z x - cis d‖ ^ 2 ∂ν = ∫ x, (2 - 2 * (Z x * starRingEnd ℂ (cis d)).re) ∂ν :=
    integral_congr_ae (hZ.mono fun x ⟨u, hu⟩ => by
      show ‖Z x - cis d‖ ^ 2 = 2 - 2 * (Z x * starRingEnd ℂ (cis d)).re
      rw [hu, norm_sub_cis_sq])
  have h2 : ∫ x, (Z x * starRingEnd ℂ (cis d)).re ∂ν = ∫ x, Real.exp (-(G x / 2)) ∂ν := by
    have h3 : ∫ x, (Z x * starRingEnd ℂ (cis d)).re ∂ν = (∫ x, Z x * starRingEnd ℂ (cis d) ∂ν).re :=
      integral_re (𝕜 := ℂ) hci
    have h4 : cis d * starRingEnd ℂ (cis d) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_cis]; norm_num
    rw [h3, integral_mul_const, hI, mul_right_comm, h4, one_mul, Complex.ofReal_re]
  have hreal : ∫ x, ‖Z x - cis d‖ ^ 2 ∂ν = ∫ x, (2 - 2 * Real.exp (-(G x / 2))) ∂ν := by
    rw [h1, integral_sub (integrable_const _) (hri.const_mul 2),
      integral_sub (integrable_const _) (hei.const_mul 2), integral_const_mul, integral_const_mul, h2]
  have hbd : ∫ x, ‖Z x - cis d‖ ^ 2 ∂ν ≤ ∫ _, ε ∂ν := by
    rw [hreal]
    refine integral_mono_ae ((integrable_const _).sub (hei.const_mul 2)) (integrable_const _)
      (hG.mono fun x hx => ?_)
    have := Real.add_one_le_exp (-(G x / 2))
    show 2 - 2 * Real.exp (-(G x / 2)) ≤ ε
    linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hDi (ae_of_all _ fun _ => sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hbd).trans ?_
  rw [integral_const, smul_eq_mul, mul_comm]
  by_cases h0 : 0 ≤ ε
  · rw [ENNReal.ofReal_mul h0, ofReal_measureReal]
  · push Not at h0
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0.le measureReal_nonneg)]
    exact zero_le

end CriticalFK.P209
