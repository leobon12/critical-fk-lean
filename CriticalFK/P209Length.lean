import IGBlueprint.Lib.N30_2AnnulusPairing
import InteractingSLE.Spec.Sobolev.GFFRegularity

/-! P209: a length-area bound for the variance of a test. If the test has radial density at most
`C / r` on `a < r < b` around `z`, and each of these circles meets the complement of the domain,
then the variance is at most `C ^ 2 (2 π) ^ 2 log (b / a)`. The angular width of the test does
not enter. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open QuantumZipper LQGMetric
open scoped ENNReal
namespace CriticalFK.P209
open IGBlueprint.Lib.N30_2AnnulusEnergy IGBlueprint.Lib.N30_2AnnulusCircle
  IGBlueprint.Lib.N30_2AnnulusPairing

/-- The radial density of `|φ|` around `z` is at most `C / r`, on `a < r < b` only. -/
def RadialBound (φ : ℂ → ℝ) (z : ℂ) (a b C : ℝ) : Prop :=
  ∀ H : ℝ → ℝ≥0∞, Measurable H → ∫⁻ w, ENNReal.ofReal |φ w| * H ‖w - z‖ ≤
    ENNReal.ofReal C * ∫⁻ r in Ioo a b, H r * ENNReal.ofReal r⁻¹

/-- The angular energy of `f` on the circle of radius `r`. -/
def angEnergy (f : ℂ → ℝ) (z : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖fderiv ℝ f (circleMap z r θ)‖ ^ 2)

theorem measurable_angEnergy {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (z : ℂ) :
    Measurable (angEnergy f z) := by
  have hG : Measurable fun w => ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) :=
    ENNReal.measurable_ofReal.comp ((hf.continuous_fderiv one_ne_zero).norm.pow 2).measurable
  have hpol : Measurable fun p : ℝ × ℝ => circleMap z p.1 p.2 := by unfold circleMap; fun_prop
  exact Measurable.lintegral_prod_right' (hG.comp hpol)

theorem point_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {z w : ℂ} (hr : 0 < ‖w - z‖)
    (hzero : ∃ w' ∈ sphere z ‖w - z‖, f w' = 0) :
    ENNReal.ofReal |f w| ^ 2 ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖w - z‖ ^ 2) * angEnergy f z ‖w - z‖ := by
  set r := ‖w - z‖
  have hw : circleMap z r (w - z).arg = w := by
    rw [circleMap, Complex.norm_mul_exp_arg_mul_I]; ring
  have h := circle_sq_le_energy hf hr hzero
    ⟨(Complex.neg_pi_lt_arg (w - z)).le, Complex.arg_le_pi (w - z)⟩
  rw [hw] at h
  let e (θ : ℝ) := ‖fderiv ℝ f (circleMap z r θ)‖ ^ 2
  have he : Continuous e :=
    ((hf.continuous_fderiv one_ne_zero).comp (continuous_circleMap z r)).norm.pow 2
  have hlin : ENNReal.ofReal (∫ θ in -Real.pi..Real.pi, e θ) = angEnergy f z r := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal (he.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _)]
    rfl
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← hlin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

theorem pairing_sq_le {φ f : ℂ → ℝ} {z : ℂ} {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C)
    (hφc : Continuous φ) (hφK : HasCompactSupport φ) (hφ : RadialBound φ z a b C)
    (hs : tsupport φ ⊆ {w | ‖w - z‖ ∈ Ioo a b})
    (hf : ContDiff ℝ 1 f) (hfK : HasCompactSupport f)
    (hzero : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, f w = 0) :
    (∫ w, f w * φ w) ^ 2 ≤ C ^ 2 * (2 * Real.pi) * Real.log (b / a) * ∫ w, ‖fderiv ℝ f w‖ ^ 2 := by
  have hD : MeasurableSet {w : ℂ | ‖w - z‖ ∈ Ioo a b} :=
    (continuous_id.sub continuous_const).norm.measurable measurableSet_Ioo
  have hfφi : Integrable fun w => f w * φ w :=
    (hf.continuous.mul hφc).integrable_of_hasCompactSupport hφK.mul_left
  let H : ℝ → ℝ≥0∞ := fun r =>
    (ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r ^ 2) * angEnergy f z r) ^ (1 / 2 : ℝ)
  have hem := measurable_angEnergy hf z
  have hHm : Measurable H := ((measurable_const.mul
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))).mul hem).pow_const _
  have half2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_mul_natCast]; norm_num
  have hpt : ∀ w, ‖w - z‖ ∈ Ioo a b → ENNReal.ofReal |f w| ≤ H ‖w - z‖ := fun w hw => by
    have h1 := point_le hf (ha.trans hw.1) (hzero _ hw)
    have h2 := ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    refine le_trans (le_of_eq ?_) h2
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have h1 : ∫⁻ w in {w : ℂ | ‖w - z‖ ∈ Ioo a b}, ENNReal.ofReal |f w * φ w| ≤
      ENNReal.ofReal C * ∫⁻ r in Ioo a b, H r * ENNReal.ofReal r⁻¹ := by
    refine le_trans (setLIntegral_mono' hD fun w hw => ?_)
      ((setLIntegral_le_lintegral _ _).trans (hφ H hHm))
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
    exact mul_le_mul_right (hpt w hw) _
  -- Cauchy-Schwarz in the radius
  have h2 : (∫⁻ r in Ioo a b, H r * ENNReal.ofReal r⁻¹) ^ 2 ≤
      ENNReal.ofReal (Real.log (b / a)) *
        (ENNReal.ofReal (2 * Real.pi) * ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2)) := by
    let p : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal r⁻¹ ^ (1 / 2 : ℝ)
    let q : ℝ → ℝ≥0∞ := fun r =>
      (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r * angEnergy f z r)) ^ (1 / 2 : ℝ)
    have hp : Measurable p := (ENNReal.measurable_ofReal.comp measurable_inv).pow_const _
    have hq : Measurable q := (measurable_const.mul
      (ENNReal.measurable_ofReal.mul hem)).pow_const _
    have e1 : ∫⁻ r in Ioo a b, H r * ENNReal.ofReal r⁻¹ = ∫⁻ r in Ioo a b, p r * q r := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr0 : 0 < r := ha.trans hr.1
      have e3 : ENNReal.ofReal r⁻¹ = (ENNReal.ofReal (r⁻¹ ^ 2)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      show (_ : ℝ≥0∞) ^ (1 / 2 : ℝ) * _ = _ ^ (1 / 2 : ℝ) * _ ^ (1 / 2 : ℝ)
      conv_lhs => rw [e3]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      congr 1
      have e4 : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r⁻¹ ^ 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hr0.ne', one_pow,
          ENNReal.ofReal_one]
      have e5 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr0.ne', ENNReal.ofReal_one]
      calc _ = ENNReal.ofReal (2 * Real.pi) * angEnergy f z r *
            (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r⁻¹ ^ 2)) := by ring
        _ = ENNReal.ofReal (2 * Real.pi) * angEnergy f z r *
            (ENNReal.ofReal r⁻¹ * ENNReal.ofReal r) := by rw [e4, e5]
        _ = _ := by ring
    rw [e1]
    refine (lintegral_mul_sq_le hp.aemeasurable hq.aemeasurable).trans ?_
    simp only [p, q, half2]
    refine mul_le_mul' (le_of_eq ?_) ?_
    · have hI : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo a b) := by
        refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
        exact continuousOn_inv₀.mono fun r hr => (ha.trans_le hr.1).ne'
      rw [← ofReal_integral_eq_lintegral_ofReal hI ((ae_restrict_iff' measurableSet_Ioo).2
        (ae_of_all _ fun r hr => inv_nonneg.2 (ha.trans hr.1).le)), ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hab.le, integral_inv_of_pos ha (ha.trans hab)]
    · rw [lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal r * angEnergy f z r from
        ENNReal.measurable_ofReal.mul hem)]
      refine mul_le_mul_right ?_ _
      have hG : Measurable fun w => ENNReal.ofReal (‖fderiv ℝ f w‖ ^ 2) :=
        ENNReal.measurable_ofReal.comp ((hf.continuous_fderiv one_ne_zero).norm.pow 2).measurable
      rw [lintegral_polar_radius z hG]
      refine (lintegral_mono_set (fun r hr => ha.trans hr.1 : Ioo a b ⊆ Ioi 0)).trans
        (lintegral_mono fun r => ?_)
      rw [angEnergy, ← lintegral_const_mul _ (show Measurable fun θ : ℝ =>
        ENNReal.ofReal (‖fderiv ℝ f (circleMap z r θ)‖ ^ 2) from
          hG.comp (continuous_circleMap z r).measurable)]
  have h3 := (ofReal_pair_sq_le hfφi hD hs).trans (pow_le_pow_left' h1 2)
  rw [mul_pow] at h3
  have h4 := h3.trans (mul_le_mul_right h2 _)
  have hL : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  have hEi := integrable_deriv_sq hf hfK
  rw [← ofReal_integral_eq_lintegral_ofReal hEi (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_pow hC, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL,
    ← ENNReal.ofReal_mul (by positivity)] at h4
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by
    have : 0 ≤ ∫ w, ‖fderiv ℝ f w‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    positivity)).1 h4
  linarith

/-- **Length-area bound for the variance.** -/
theorem cov_le_of_radial {Ω : TopologicalSpace.Opens ℂ} (hΩ : ZBAdmissible Ω) (φ : TestOn Ω)
    {z : ℂ} {a b C : ℝ} (ha : 0 < a) (hab : a < b) (hC : 0 ≤ C) (hφ : RadialBound φ z a b C)
    (hs : tsupport φ ⊆ {w | ‖w - z‖ ∈ Ioo a b})
    (hcross : ∀ r ∈ Ioo a b, ∃ w ∈ sphere z r, w ∉ (Ω : Set ℂ)) :
    zeroGFFTestCov Ω φ φ ≤ C ^ 2 * (2 * Real.pi) ^ 2 * Real.log (b / a) := by
  have hL : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab.le)
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall hΩ (by positivity) fun v hv => ?_
  have h := pairing_sq_le ha hab hC φ.continuous φ.hasCompactSupport hφ hs
    (hv.1.of_le (by simp)) hv.2.1 fun r hr => by
      obtain ⟨w, hw, hwΩ⟩ := hcross r hr
      exact ⟨w, hw, image_eq_zero_of_notMem_tsupport fun h' => hwΩ (hv.2.2 h')⟩
  have he : ∫ w, ‖fderiv ℝ v w‖ ^ 2 = 2 * Real.pi * dirichletEnergyOn Ω v := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset hv.2.2, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  rw [he] at h
  linarith

end CriticalFK.P209
