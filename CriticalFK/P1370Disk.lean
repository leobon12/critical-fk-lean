import SupercriticalConformalCovariance.TV.DiskCovariance
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! P1370: the Green energy of a radial density in the unit disk. The circle average of the
Green function at log-depth `x` is at most `x`; Tonelli in polar coordinates does the rest. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal ComplexConjugate
namespace CriticalFK.P1370

/-- The Green function of the unit disk. -/
def gr (z w : ℂ) : ℝ := log ‖1 - z * conj w‖ - log ‖z - w‖

theorem discG_eq (z w : ℂ) : QuantumZipper.K3.discG 0 1 z w = gr z w := by
  simp [QuantumZipper.K3.discG, gr]

theorem measurable_gr (z : ℂ) : Measurable (gr z) := by
  have h : Measurable fun w : ℂ => conj w := Complex.continuous_conj.measurable
  unfold gr
  fun_prop

theorem gr_nonneg {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hne : w ≠ z) : 0 ≤ gr z w := by
  refine sub_nonneg.2 (log_le_log (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)) ?_)
  have h1 : ‖1 - z * conj w‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have h2 : 0 ≤ (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith [norm_nonneg w])
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

theorem gr_split (z : ℂ) : gr z = (fun w => log ‖1 - conj z * w‖) - fun w => log ‖w - z‖ := by
  funext w
  have h : ‖1 - z * conj w‖ = ‖1 - conj z * w‖ := by
    rw [← Complex.norm_conj]; simp
  rw [gr, Pi.sub_apply, h, norm_sub_rev z w]

theorem circle_int (z : ℂ) (r : ℝ) : CircleIntegrable (gr z) 0 r := by
  rw [gr_split]
  refine CircleIntegrable.sub ?_ (circleIntegrable_log_norm_sub_const r)
  exact MeromorphicOn.circleIntegrable_log_norm (f := fun w => 1 - conj z * w) fun w _ => by fun_prop

theorem circle_avg {z : ℂ} {r : ℝ} (hz : ‖z‖ < 1) (h0 : 0 < r) (h1 : r < 1) :
    circleAverage (gr z) 0 r ≤ -log r := by
  have e1 : circleAverage (fun w => log ‖1 - conj z * w‖) 0 r = 0 := by
    rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq]
    · simp
    · intro w hw
      refine AnalyticAt.harmonicAt_log_norm (f := fun w => 1 - conj z * w) (by fun_prop) ?_
      intro h
      have h2 : ‖conj z * w‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_mul, Complex.norm_conj] at h2
      have h3 : ‖w‖ ≤ r := by simpa [abs_of_pos h0] using hw
      nlinarith [norm_nonneg z, norm_nonneg w]
  have i1 : CircleIntegrable (fun w => log ‖1 - conj z * w‖) 0 r :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun w => 1 - conj z * w) fun w _ => by fun_prop
  rw [gr_split, circleAverage_sub i1 (circleIntegrable_log_norm_sub_const r), e1,
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog h0.ne']
  linarith [posLog_nonneg (x := r⁻¹ * ‖0 - z‖)]

/-- The average, on the angles of the polar coordinates. -/
theorem angle_bound {z : ℂ} {r : ℝ} (hz : ‖z‖ < 1) (h0 : 0 < r) (h1 : r < 1) :
    ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (gr z (circleMap 0 r θ)) ≤
      ENNReal.ofReal (-log r) * ENNReal.ofReal (2 * π) := by
  have hper : (fun θ => gr z (circleMap 0 r θ)).Periodic (2 * π) := fun x => by
    simp [periodic_circleMap 0 r x]
  have hint : IntegrableOn (fun θ => gr z (circleMap 0 r θ)) (Ioo (-π) π) := by
    have h2 : IntervalIntegrable (fun θ => gr z (circleMap 0 r θ)) volume (-π) π :=
      hper.intervalIntegrable₀ (by positivity) (circle_int z r) _ _
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).1 h2).mono_set
      Ioo_subset_Ioc_self
  have hnn : ∀ᵐ θ ∂volume.restrict (Ioo (-π) π), 0 ≤ gr z (circleMap 0 r θ) := by
    have hc : (circleMap 0 r ⁻¹' {z}).Countable := (countable_singleton _).preimage_circleMap 0 h0.ne'
    filter_upwards [ae_restrict_of_ae (hc.ae_notMem volume)] with θ hθ
    exact gr_nonneg hz (by simpa [abs_of_pos h0] using h1) hθ
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← ENNReal.ofReal_mul (by linarith [log_neg h0 h1])]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : ∫ θ in Ioo (-π) π, gr z (circleMap 0 r θ) = 2 * π * circleAverage (gr z) 0 r := by
    rw [circleAverage_def, smul_eq_mul, mul_inv_cancel_left₀ (by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have := hper.intervalIntegral_add_eq (-π) 0
    rw [zero_add] at this
    rw [← this]; congr 1; ring
  rw [h3, mul_comm]
  exact mul_le_mul_of_nonneg_right (circle_avg hz h0 h1) (by positivity)

/-- The radial density `b(-log |w|)/(2π |w|²)`. -/
def rad (b : ℝ → ℝ) (w : ℂ) : ℝ := b (-log ‖w‖) / (2 * π * ‖w‖ ^ 2)

variable {b : ℝ → ℝ} {a u : ℝ}

theorem rad_nonneg (hb : ∀ x, 0 ≤ b x) (w : ℂ) : 0 ≤ rad b w := div_nonneg (hb _) (by positivity)

theorem measurable_rad (hb : Measurable b) : Measurable (rad b) := by unfold rad; fun_prop

theorem polar_eq (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]; push_cast; rfl

theorem lint_polar {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r * F (circleMap 0 r θ) := by
  rw [← Complex.lintegral_comp_polarCoord_symm F, polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict]
  simp only [polar_eq, smul_eq_mul]
  refine lintegral_prod _ (Measurable.aemeasurable ?_)
  have h : Measurable fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    unfold circleMap; fun_prop
  exact (measurable_fst.ennreal_ofReal).mul (hF.comp h)

theorem potential_bound (hbm : Measurable b) (hb : ∀ x, 0 ≤ b x) (ha : 0 < a)
    (hs : ∀ x, b x ≠ 0 → x ∈ Icc a u) {z : ℂ} (hz : ‖z‖ < 1) :
    ∫⁻ w, ENNReal.ofReal (rad b w * gr z w) ≤ ENNReal.ofReal u * ∫⁻ w, ENNReal.ofReal (rad b w) := by
  have hm := measurable_rad hbm
  rw [lint_polar (F := fun w => ENNReal.ofReal (rad b w * gr z w))
      (hm.mul (measurable_gr z)).ennreal_ofReal, lint_polar hm.ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have hn : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by simp [abs_of_pos hr]
  have hc : ∀ θ, rad b (circleMap 0 r θ) = b (-log r) / (2 * π * r ^ 2) := fun θ => by
    rw [rad, hn]
  simp only [hc]
  set c := b (-log r) / (2 * π * r ^ 2)
  have hc0 : 0 ≤ c := div_nonneg (hb _) (by positivity)
  by_cases h : b (-log r) = 0
  · simp [c, h]
  have hr' := hs _ h
  have hr1 : r < 1 := by
    by_contra h'
    linarith [log_nonneg (not_lt.1 h'), hr'.1]
  simp only [ENNReal.ofReal_mul hc0]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hv : ∫⁻ _ in Ioo (-π) π, ENNReal.ofReal r * ENNReal.ofReal c =
      ENNReal.ofReal r * ENNReal.ofReal c * ENNReal.ofReal (2 * π) := by
    rw [setLIntegral_const, Real.volume_Ioo]; congr 2; ring
  rw [hv]
  calc _ ≤ ENNReal.ofReal r * (ENNReal.ofReal c * (ENNReal.ofReal u * ENNReal.ofReal (2 * π))) := by
        gcongr
        refine (angle_bound hz hr hr1).trans ?_
        gcongr
        exact hr'.2
    _ = _ := by ring

theorem integral_rad (b : ℝ → ℝ) : ∫ w, rad b w = ∫ x, b x := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have h1 : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π, p.1 • rad b (Complex.polarCoord.symm p) =
      (b (-log p.1) / (2 * π * p.1)) * (fun _ : ℝ => (1 : ℝ)) p.2 := fun p hp => by
    have hp1 : 0 < p.1 := hp.1
    rw [rad, Complex.norm_polarCoord_symm, abs_of_pos hp1]
    simp only [smul_eq_mul, mul_one]
    field_simp
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h1, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => b (-log r) / (2 * π * r)) (fun _ : ℝ => (1 : ℝ))]
  have h2 : ∫ _ in Ioo (-π) π, (1 : ℝ) = 2 * π := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [pi_pos])]
    simp; ring
  have h3 := integral_image_eq_integral_abs_deriv_smul (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn
    (fun r : ℝ => b (-log r) / (2 * π * r))
  rw [image_univ, range_exp] at h3
  rw [h2, h3, setIntegral_univ, ← integral_mul_const, ← integral_neg_eq_self b]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have := exp_pos x
  simp only [smul_eq_mul, log_exp, abs_of_pos this]
  field_simp

/-- **The energy of a radial density.** -/
theorem energy_disk (hbm : Measurable b) (hb : ∀ x, 0 ≤ b x) (ha : 0 < a) (hau : a ≤ u)
    (hs : ∀ x, b x ≠ 0 → x ∈ Icc a u)
    (χ : LQGMetric.TestOn ⟨ball (0 : ℂ) 1, isOpen_ball⟩) (hχ : ⇑χ =ᵐ[volume] rad b) :
    QuantumZipper.zeroGFFTestCov (ball (0 : ℂ) 1) χ χ ≤ u * (∫ w, χ w) ^ 2 := by
  have hI := SupercriticalConformalCovariance.TV.integrable_discG_test_mul one_pos χ χ
  rw [SupercriticalConformalCovariance.TV.zeroGFFTestCov_disk_eq_discG one_pos χ χ,
    integral_prod _ hI]
  have hi : Integrable (χ : ℂ → ℝ) := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hir : Integrable (rad b) := hi.congr hχ
  set M := ∫ w, χ w with hM
  have hMr : M = ∫ w, rad b w := integral_congr_ae hχ
  have hM0 : 0 ≤ M := hMr ▸ integral_nonneg (rad_nonneg hb)
  have hpot : ∀ z, ‖z‖ < 1 → ∫ w, rad b w * gr z w ≤ u * M := fun z hz => by
    have hnn : ∀ᵐ w : ℂ, 0 ≤ rad b w * gr z w := by
      filter_upwards [(countable_singleton z).ae_notMem volume] with w hw
      by_cases h : b (-log ‖w‖) = 0
      · simp [rad, h]
      refine mul_nonneg (rad_nonneg hb w) (gr_nonneg hz ?_ hw)
      by_contra h'
      linarith [log_nonneg (not_lt.1 h'), (hs _ h).1]
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((measurable_rad hbm).mul (measurable_gr z)).aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (ha.le.trans hau) hM0) ?_
    rw [ENNReal.ofReal_mul (ha.le.trans hau), hMr,
      ofReal_integral_eq_lintegral_ofReal hir (Eventually.of_forall (rad_nonneg hb))]
    exact potential_bound hbm hb ha hs hz
  have hle : ∀ᵐ z : ℂ, ∫ w, χ z * χ w * QuantumZipper.K3.discG 0 1 z w ≤ χ z * (u * M) := by
    filter_upwards [hχ] with z hz
    have e : ∫ w, χ z * χ w * QuantumZipper.K3.discG 0 1 z w = χ z * ∫ w, rad b w * gr z w := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hχ] with w hw
      rw [discG_eq, hw, mul_assoc]
    rw [e]
    by_cases h : z ∈ ball (0 : ℂ) 1
    · exact mul_le_mul_of_nonneg_left (hpot z (mem_ball_zero_iff.1 h)) (hz ▸ rad_nonneg hb z)
    · have h0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (χ.tsupport_subset h')
      rw [h0, zero_mul, zero_mul]
  refine (integral_mono_ae hI.integral_prod_left (hi.mul_const _) hle).trans_eq ?_
  rw [integral_mul_const]; ring

#print axioms energy_disk
end CriticalFK.P1370
