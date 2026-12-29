import CriticalFK.P1223Defs
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import IGBlueprint.Lib.N37_3Strip

/-! P1223: integration by parts twice against the smoothed quadrant is an average over a small
square. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint TopologicalSpace
namespace CriticalFK.P1223

theorem G_deriv_nonneg {m : ℝ} (hm : 0 < m) (t : ℝ) : 0 ≤ deriv (G m) t := by
  have h : Monotone (G m) := fun a b hab =>
    Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left hab hm.le)
  exact h.deriv_nonneg

theorem G_deriv_zero {m : ℝ} (hm : 0 < m) {t : ℝ} (ht : t ∉ Icc 0 (1 / m)) :
    deriv (G m) t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have : G m =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
      exact Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_lt hs))
    rw [this.deriv_eq, deriv_const]
  · have : G m =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
      refine Real.smoothTransition.one_of_one_le ?_
      have := (div_lt_iff₀ hm).1 hs
      linarith
    rw [this.deriv_eq, deriv_const]

theorem G_deriv_smooth (m : ℝ) : ContDiff ℝ 1 (deriv (G m)) :=
  ((contDiff_G m).of_le (m := 2) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).deriv' (n := 1)

theorem G_deriv_integrable {m : ℝ} (hm : 0 < m) : Integrable (deriv (G m)) :=
  (G_deriv_smooth m).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_Icc fun _ ht => G_deriv_zero hm ht)

theorem G_deriv_integral {m : ℝ} (hm : 0 < m) : ∫ t, deriv (G m) t = 1 := by
  have hd (t : ℝ) : HasDerivAt (G m) (deriv (G m) t) t :=
    (((contDiff_G m).differentiable (by simp)) t).hasDerivAt
  have h0 : Tendsto (G m) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with s hs
    exact (Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hm.le hs)).symm
  have h1 : Tendsto (G m) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ici_mem_atTop (1 / m)] with s hs
    refine (Real.smoothTransition.one_of_one_le ?_).symm
    have := (div_le_iff₀ hm).1 hs
    linarith
  rw [integral_of_hasDerivAt_of_tendsto hd (G_deriv_integrable hm) h0 h1, sub_zero]

theorem rho_nonneg {m : ℝ} (hm : 0 < m) (r : ℂ) : 0 ≤ rho m r :=
  mul_nonneg (G_deriv_nonneg hm _) (G_deriv_nonneg hm _)

theorem continuous_rho (m : ℝ) : Continuous (rho m) :=
  ((G_deriv_smooth m).continuous.comp Complex.continuous_re).mul
    ((G_deriv_smooth m).continuous.comp Complex.continuous_im)

/-- The averaging measure. -/
def nu (m : ℝ) : Measure ℂ := volume.withDensity fun r => ENNReal.ofReal (rho m r)

theorem prob_nu {m : ℝ} (hm : 0 < m) : IsProbabilityMeasure (nu m) := by
  constructor
  have hi : Integrable (rho m) :=
    Lib.N37_3St.integrable_re_im (G_deriv_integrable hm) (G_deriv_integrable hm)
  rw [nu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (rho_nonneg hm))]
  have : ∫ r, rho m r = 1 := by
    simp only [rho]
    rw [Lib.N37_3St.integral_re_im, G_deriv_integral hm, one_mul]
  rw [this, ENNReal.ofReal_one]

theorem rho_zero {m : ℝ} (hm : 0 < m) {r : ℂ} (h : ¬ (r.re ∈ Icc 0 (1 / m) ∧ r.im ∈ Icc 0 (1 / m))) :
    rho m r = 0 := by
  rcases not_and_or.1 h with h | h
  · rw [rho, G_deriv_zero hm h, zero_mul]
  · rw [rho, G_deriv_zero hm h, mul_zero]

theorem ae_nu {m : ℝ} (hm : 0 < m) :
    ∀ᵐ y ∂nu m, y.re ∈ Icc 0 (1 / m) ∧ y.im ∈ Icc 0 (1 / m) := by
  rw [nu, ae_withDensity_iff (continuous_rho m).measurable.ennreal_ofReal]
  refine Eventually.of_forall fun y hy => ?_
  by_contra h
  exact hy (by rw [rho_zero hm h, ENNReal.ofReal_zero])

theorem ae_nu_norm {m : ℝ} (hm : 0 < m) : ∀ᵐ y ∂nu m, ‖y‖ ≤ 2 / m := by
  filter_upwards [ae_nu hm] with y hy
  have h := Complex.norm_le_abs_re_add_abs_im y
  rw [abs_of_nonneg hy.1.1, abs_of_nonneg hy.2.1] at h
  have e : 2 / m = 1 / m + 1 / m := by ring
  linarith [hy.1.2, hy.2.2]

/-- Derivative of a product of functions of the two coordinates of `p - q`. -/
theorem fderiv_prod {g h : ℝ → ℝ} (hg : Differentiable ℝ g) (hh : Differentiable ℝ h)
    (p q v : ℂ) :
    DifferentiableAt ℝ (fun q : ℂ => g (p - q).re * h (p - q).im) q ∧
    fderiv ℝ (fun q : ℂ => g (p - q).re * h (p - q).im) q v =
      -(deriv g (p - q).re * v.re * h (p - q).im) - g (p - q).re * (deriv h (p - q).im * v.im) := by
  have hs : HasFDerivAt (fun q : ℂ => p - q) (-(ContinuousLinearMap.id ℝ ℂ)) q :=
    (hasFDerivAt_id q).const_sub p
  have h1 : HasFDerivAt (fun q : ℂ => (p - q).re)
      (Complex.reCLM.comp (-(ContinuousLinearMap.id ℝ ℂ))) q := Complex.reCLM.hasFDerivAt.comp q hs
  have h2 : HasFDerivAt (fun q : ℂ => (p - q).im)
      (Complex.imCLM.comp (-(ContinuousLinearMap.id ℝ ℂ))) q := Complex.imCLM.hasFDerivAt.comp q hs
  have a1 := (hg (p - q).re).hasDerivAt.comp_hasFDerivAt q h1
  have a2 := (hh (p - q).im).hasDerivAt.comp_hasFDerivAt q h2
  have a := a1.mul a2
  refine ⟨a.differentiableAt, ?_⟩
  have e := a.fderiv
  have e' : fderiv ℝ (fun q : ℂ => g (p - q).re * h (p - q).im) q = _ := e
  rw [e']
  simp
  ring

/-- **Integration by parts in both variables.** -/
theorem integral_mx_st {χ : ℂ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hc : HasCompactSupport χ) {m : ℝ} (hm : 0 < m) (p : ℂ) :
    ∫ q, mx χ q * st m (p - q) = ∫ y, χ (p - y) ∂nu m := by
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  set χ1 : ℂ → ℝ := fun w => fderiv ℝ χ w 1 with hχ1
  have h1d : ContDiff ℝ 1 χ1 := (hχ2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h1c : HasCompactSupport χ1 := hc.fderiv_apply (𝕜 := ℝ) 1
  have h2c : HasCompactSupport fun q => fderiv ℝ χ1 q Complex.I := h1c.fderiv_apply (𝕜 := ℝ) _
  have h2k : Continuous fun q => fderiv ℝ χ1 q Complex.I :=
    (h1d.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hGd : Differentiable ℝ (G m) := (contDiff_G m).differentiable (by simp)
  have hGc : Continuous (G m) := (contDiff_G m).continuous
  have hDd : Differentiable ℝ (deriv (G m)) := (G_deriv_smooth m).differentiable one_ne_zero
  have hDc : Continuous (deriv (G m)) := (G_deriv_smooth m).continuous
  have hu (q : ℂ) := fderiv_prod hGd hGd p q Complex.I
  have hv (q : ℂ) := fderiv_prod hGd hDd p q 1
  have s1 : ∫ q, (G m (p - q).re * G m (p - q).im) * fderiv ℝ χ1 q Complex.I =
      ∫ q, (G m (p - q).re * deriv (G m) (p - q).im) * fderiv ℝ χ q 1 := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, ← integral_neg]
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [(hu q).2, Complex.I_re, Complex.I_im, hχ1]
      ring
    · simp only [(hu _).2]
      refine Continuous.integrable_of_hasCompactSupport ?_ h1c.mul_left
      have := h1d.continuous
      fun_prop
    · refine Continuous.integrable_of_hasCompactSupport ?_ h2c.mul_left
      fun_prop
    · refine Continuous.integrable_of_hasCompactSupport ?_ h1c.mul_left
      have := h1d.continuous
      fun_prop
    · exact fun q _ => (hu q).1
    · exact fun q _ => (h1d.differentiable one_ne_zero) q
  have s2 : ∫ q, (G m (p - q).re * deriv (G m) (p - q).im) * fderiv ℝ χ q 1 =
      ∫ q, rho m (p - q) * χ q := by
    have hk : Continuous fun q => fderiv ℝ χ q 1 := h1d.continuous
    have hχc := hχ.continuous
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, ← integral_neg]
    · refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [(hv q).2, Complex.one_re, Complex.one_im, rho]
      ring
    · simp only [(hv _).2, Complex.one_im, mul_zero, sub_zero]
      refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      fun_prop
    · refine Continuous.integrable_of_hasCompactSupport ?_ h1c.mul_left
      fun_prop
    · refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
      fun_prop
    · exact fun q _ => (hv q).1
    · exact fun q _ => (hχ.differentiable (by simp)) q
  have s3 : ∫ q, rho m (p - q) * χ q = ∫ y, rho m y * χ (p - y) := by
    rw [← integral_sub_left_eq_self (fun y => rho m y * χ (p - y)) volume p]
    simp only [sub_sub_cancel]
  rw [nu, integral_withDensity_eq_integral_toReal_smul
    (continuous_rho m).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (rho_nonneg hm _), smul_eq_mul]
  rw [← s3, ← s2, ← s1]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [mx, st, hχ1]
  ring

end CriticalFK.P1223
