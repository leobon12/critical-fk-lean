import CriticalFK.P30Weak1
import CriticalFK.S16DefsConformal
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! P30: a continuous map with weak derivatives in `L²_loc`, almost everywhere differentiable with
positive Jacobian and distortion tensor one, is holomorphic. The weak derivatives are the classical
ones at almost every point; the mollified maps satisfy the Cauchy-Riemann equation. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric IGBlueprint
open scoped Convolution
namespace CriticalFK.P30

/-- Positive Jacobian and distortion one: the differential is complex linear. -/
theorem cr_of_distortion {A : ℂ →L[ℝ] ℂ} (h0 : 0 < (S16.differentialMatrix A).det)
    (h : S16.distortionTensor A = 1) : A Complex.I = Complex.I * A 1 := by
  set a := (A 1).re with ha
  set b := (A 1).im with hb
  set c := (A Complex.I).re with hc
  set d := (A Complex.I).im with hd
  have hdet : (S16.differentialMatrix A).det = a * d - c * b := by
    rw [Matrix.det_fin_two]; rfl
  rw [S16.distortionTensor, abs_of_pos h0] at h
  have h1 : (S16.differentialMatrix A).transpose * S16.differentialMatrix A =
      (S16.differentialMatrix A).det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← h, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  have h00 := congrFun (congrFun h1 0) 0
  have h11 := congrFun (congrFun h1 1) 1
  rw [hdet] at h00 h11
  have e00 : a * a + b * b = a * d - c * b := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, S16.differentialMatrix, Matrix.transpose_apply]
      using h00
  have e11 : c * c + d * d = a * d - c * b := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, S16.differentialMatrix, Matrix.transpose_apply]
      using h11
  have k1 : a = d := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  have k2 : c = -b := by nlinarith [sq_nonneg (a - d), sq_nonneg (b + c)]
  apply Complex.ext
  · rw [Complex.I_mul_re]; exact k2
  · rw [Complex.I_mul_im]; exact k1.symm

section
variable {U : Window} {f : ℂ → ℂ} {g : Fin 2 → ℂ → ℂ} {z₀ : ℂ} {r : ℝ}

/-- The weak derivative against a shifted kernel. -/
theorem weak_ker (hK : closedBall z₀ (3 * r) ⊆ points U)
    (hw : ∀ φ : Test U, ∀ i : Fin 2,
      (∫ z, ((fderiv ℝ (fun w => φ w) z (![1, Complex.I] i) : ℝ) : ℂ) * f z) =
      -(∫ z, (φ z : ℂ) * g i z)) {s : ℝ} (hs : 0 < s) (hsr : 2 * s < r) {z : ℂ}
    (hz : z ∈ ball z₀ (2 * r)) (i : Fin 2) :
    ∫ w, fderiv ℝ (ker s hs) (z - w) (![1, Complex.I] i) • (closedBall z₀ (3 * r)).indicator f w =
      ∫ w, ker s hs (z - w) • (closedBall z₀ (3 * r)).indicator (g i) w := by
  have hin : ∀ w, ‖z - w‖ ≤ 2 * s → w ∈ closedBall z₀ (3 * r) := fun w hw => by
    rw [mem_closedBall]; rw [mem_ball] at hz
    have := dist_triangle w z z₀
    rw [dist_comm w z, dist_eq_norm z w] at this; linarith
  have hts : tsupport (fun w => ker s hs (z - w)) ⊆ closedBall z₀ (3 * r) := by
    refine closure_minimal (fun w hw => hin w ?_) isClosed_closedBall
    by_contra hc
    exact hw (ker_zero hs (not_le.1 hc)).1
  let φ : Test U := ⟨fun w => ker s hs (z - w),
    (ker_smooth hs).comp (contDiff_const.sub contDiff_id), supp_sub (ker_supp hs) z,
    hts.trans hK⟩
  have h := hw φ i
  have h1 : ∀ w, fderiv ℝ (fun w => φ w) w (![1, Complex.I] i) =
      -(fderiv ℝ (ker s hs) (z - w) (![1, Complex.I] i)) := fun w => by
    have e : (fun w => φ w) = fun w => ker s hs (z - w) := rfl
    rw [e, (hasFDerivAt_ker_sub hs z w).fderiv]; rfl
  simp only [h1, Complex.ofReal_neg, neg_mul, integral_neg, neg_inj] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
    (h.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)))
  · by_cases hw' : ‖z - w‖ ≤ 2 * s
    · simp only [indicator_of_mem (hin w hw'), Complex.real_smul]
    · simp only [(ker_zero hs (not_le.1 hw')).2]; simp
  · show (ker s hs (z - w) : ℂ) * g i w = _
    by_cases hw' : ‖z - w‖ ≤ 2 * s
    · simp only [indicator_of_mem (hin w hw'), Complex.real_smul]
    · simp only [(ker_zero hs (not_le.1 hw')).1]; simp

theorem integrable_f (hc : ContinuousOn f (points U)) (hK : closedBall z₀ (3 * r) ⊆ points U) :
    Integrable ((closedBall z₀ (3 * r)).indicator f) :=
  (integrable_indicator_iff measurableSet_closedBall).2
    ((hc.mono hK).integrableOn_compact (isCompact_closedBall _ _))

theorem integrable_g {h : ℂ → ℂ} (hm : Measurable h)
    (h2 : IntegrableOn (fun z => ‖h z‖ ^ 2) (closedBall z₀ (3 * r)) volume) :
    Integrable ((closedBall z₀ (3 * r)).indicator h) := by
  rw [integrable_indicator_iff measurableSet_closedBall]
  have : IsFiniteMeasure (volume.restrict (closedBall z₀ (3 * r))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 h2).integrable one_le_two

theorem conv_eq {s : ℝ} (hs : 0 < s) (F : ℂ → ℂ) (z : ℂ) :
    ((bmp s hs).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) z =
      ∫ w, ker s hs (z - w) • F w := by
  rw [convolution_eq_swap]; rfl

/-- The weak derivatives are the classical ones. -/
theorem weak_eq_classical (hr : 0 < r) (hc : ContinuousOn f (points U))
    (hK : closedBall z₀ (3 * r) ⊆ points U) (hm : ∀ i, Measurable (g i))
    (h2 : ∀ i, IntegrableOn (fun z => ‖g i z‖ ^ 2) (closedBall z₀ (3 * r)) volume)
    (hw : ∀ φ : Test U, ∀ i : Fin 2,
      (∫ z, ((fderiv ℝ (fun w => φ w) z (![1, Complex.I] i) : ℝ) : ℂ) * f z) =
      -(∫ z, (φ z : ℂ) * g i z)) (i : Fin 2) :
    ∀ᵐ z, z ∈ ball z₀ (2 * r) → DifferentiableAt ℝ f z →
      g i z = fderiv ℝ f z (![1, Complex.I] i) := by
  let s : ℕ → ℝ := fun n => r / 4 * (1 / ((n : ℝ) + 1))
  have hs : ∀ n, 0 < s n := fun n => by positivity
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 4)
    rwa [mul_zero] at this
  have hsr : ∀ n, 2 * s n < r := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have : s n ≤ r / 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hG := integrable_g (z₀ := z₀) (r := r) (hm i) (h2 i)
  have ho : Tendsto (fun n => (bmp (s n) (hs n)).rOut) atTop (𝓝 0) := by
    simpa [bmp] using hs0.const_mul 2
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure ℂ)) (φ := fun n => bmp (s n) (hs n)) (l := atTop) (K := 2) ho
    (Eventually.of_forall fun n => le_rfl) hG.locallyIntegrable] with z h1 hz hd
  have hzK : z ∈ interior (closedBall z₀ (3 * r)) := by
    rw [interior_closedBall _ (by positivity)]; exact ball_subset_ball (by linarith) hz
  have hzK' := mem_interior_iff_mem_nhds.1 hzK
  have hF : HasFDerivAt ((closedBall z₀ (3 * r)).indicator f) (fderiv ℝ f z) z :=
    hd.hasFDerivAt.congr_of_eventuallyEq (by
      filter_upwards [hzK'] with w hw; exact indicator_of_mem hw _)
  have h3 := tendsto_ker_deriv (integrable_f hc hK).locallyIntegrable hF (![1, Complex.I] i) hs hs0
  have h4 : ∀ n, ∫ w, fderiv ℝ (ker (s n) (hs n)) (z - w) (![1, Complex.I] i) •
      (closedBall z₀ (3 * r)).indicator f w =
      ((bmp (s n) (hs n)).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (closedBall z₀ (3 * r)).indicator (g i)) z := fun n => by
    rw [conv_eq, weak_ker hK hw (hs n) (hsr n) hz i]
  simp only [h4] at h3
  have := tendsto_nhds_unique h1 h3
  rwa [indicator_of_mem (mem_of_mem_nhds hzK')] at this

/-- The derivative of the mollified map. -/
theorem hasFDerivAt_moll {s : ℝ} (hs : 0 < s) {F : ℂ → ℂ} (hF : LocallyIntegrable F volume)
    (z : ℂ) : ∃ B : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => ∫ w, ker s hs (z - w) • F w) B z ∧
      ∀ e, B e = ∫ w, fderiv ℝ (ker s hs) (z - w) e • F w := by
  have h1 := (ker_supp hs).hasFDerivAt_convolution_left (μ := (volume : Measure ℂ))
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)
    ((ker_smooth hs).of_le (by exact_mod_cast le_top)) hF z
  have e1 : (ker s hs ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F) =
      fun z => ∫ w, ker s hs (z - w) • F w := funext fun y => conv_eq hs F y
  rw [e1] at h1
  refine ⟨_, h1, fun e => ?_⟩
  have hc' : HasCompactSupport (fderiv ℝ (ker s hs)) := (ker_supp hs).fderiv (𝕜 := ℝ)
  have hex := hc'.convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ) (ker_fd_cont hs) hF z
  rw [convolution_def, ContinuousLinearMap.integral_apply hex.integrable]
  have : ∀ t, (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ).precompL ℂ)
      (fderiv ℝ (ker s hs) t) (F (z - t))) e = fderiv ℝ (ker s hs) t e • F (z - t) := fun t => by
    rw [ContinuousLinearMap.precompL_apply]; rfl
  simp only [this]
  rw [← integral_sub_left_eq_self (fun t => fderiv ℝ (ker s hs) t e • F (z - t)) volume z]
  simp only [sub_sub_cancel]

/-- The local statement. -/
theorem holo_ball (hr : 0 < r) (hc : ContinuousOn f (points U))
    (hK : closedBall z₀ (3 * r) ⊆ points U) (hm : ∀ i, Measurable (g i))
    (h2 : ∀ i, IntegrableOn (fun z => ‖g i z‖ ^ 2) (closedBall z₀ (3 * r)) volume)
    (hw : ∀ φ : Test U, ∀ i : Fin 2,
      (∫ z, ((fderiv ℝ (fun w => φ w) z (![1, Complex.I] i) : ℝ) : ℂ) * f z) =
      -(∫ z, (φ z : ℂ) * g i z))
    (hd : ∀ᵐ x ∂volume.restrict (points U), DifferentiableAt ℝ f x ∧
      0 < (S16.differentialMatrix (fderiv ℝ f x)).det ∧ S16.fieldDistortion f x = 1) :
    DifferentiableOn ℂ f (ball z₀ r) := by
  let s : ℕ → ℝ := fun n => r / 4 * (1 / ((n : ℝ) + 1))
  have hs : ∀ n, 0 < s n := fun n => by positivity
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 4)
    rwa [mul_zero] at this
  have hsr : ∀ n, 2 * s n < r := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have : s n ≤ r / 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  set K := closedBall z₀ (3 * r) with hKdef
  have hF := integrable_f hc hK
  let u : ℕ → ℂ → ℂ := fun n z => ∫ w, ker (s n) (hs n) (z - w) • K.indicator f w
  have hUm : MeasurableSet (points U) := U.isOpen.measurableSet
  -- Cauchy-Riemann for the weak derivatives
  have hcr : ∀ᵐ z, z ∈ ball z₀ (2 * r) → g 1 z = Complex.I * g 0 z := by
    filter_upwards [weak_eq_classical hr hc hK hm h2 hw 0, weak_eq_classical hr hc hK hm h2 hw 1,
      (ae_restrict_iff' hUm).1 hd] with z h0 h1 h3 hz
    obtain ⟨h4, h5, h6⟩ := h3 (hK (ball_subset_closedBall (ball_subset_ball (by linarith) hz)))
    rw [h0 hz h4, h1 hz h4]
    exact cr_of_distortion h5 h6
  have hu : ∀ n, DifferentiableOn ℂ (u n) (ball z₀ r) := by
    intro n z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    obtain ⟨B, hB, hBe⟩ := hasFDerivAt_moll (hs n) hF.locallyIntegrable z
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hB.differentiableAt, ?_⟩
    have hz2 : z ∈ ball z₀ (2 * r) := ball_subset_ball (by linarith) hz
    have e0 := weak_ker hK hw (hs n) (hsr n) hz2 0
    have e1 := weak_ker hK hw (hs n) (hsr n) hz2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    rw [hB.fderiv, hBe, hBe, e0, e1, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcr] with w hw
    by_cases h : ‖z - w‖ ≤ 2 * s n
    · have hw2 : w ∈ ball z₀ (2 * r) := by
        rw [mem_ball] at hz ⊢
        have := dist_triangle w z z₀
        rw [dist_comm w z, dist_eq_norm z w] at this
        linarith [hsr n]
      have hwK : w ∈ closedBall z₀ (3 * r) :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hw2)
      simp only [indicator_of_mem hwK, hw hw2, Complex.real_smul]; ring
    · simp only [(ker_zero (hs n) (not_le.1 h)).1]; simp
  have hlim : TendstoUniformlyOn u f atTop (ball z₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have huc := (isCompact_closedBall z₀ (3 * r)).uniformContinuousOn_of_continuous (hc.mono hK)
    obtain ⟨δ, hδ, h3⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by positivity)
    filter_upwards [hs0.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity))] with n hn z hz
    have hzK : z ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
    have h4 := (bmp (s n) (hs n)).dist_normed_convolution_le (μ := (volume : Measure ℂ))
      (g := K.indicator f) (x₀ := z) (ε := ε / 2) hF.aestronglyMeasurable (fun x hx => by
        have hx' : dist x z < 2 * s n := hx
        have hxK : x ∈ K := by
          rw [hKdef, mem_closedBall]; rw [mem_ball] at hz
          linarith [dist_triangle x z z₀, hsr n]
        rw [indicator_of_mem hxK, indicator_of_mem hzK]
        exact (h3 x hxK z hzK (by linarith)).le)
    rw [conv_eq, indicator_of_mem hzK] at h4
    rw [dist_comm]; exact h4.trans_lt (by linarith)
  exact hlim.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hu) isOpen_ball

end

theorem holomorphic_of_distortion_one (U : Window) (f : ℂ → ℂ) (hc : ContinuousOn f (points U))
    (hW : S16.W12On U f)
    (hd : ∀ᵐ x ∂volume.restrict (points U), DifferentiableAt ℝ f x ∧
      0 < (S16.differentialMatrix (fderiv ℝ f x)).det ∧ S16.fieldDistortion f x = 1) :
    DifferentiableOn ℂ f (points U) := by
  obtain ⟨g, hm, h2, hw⟩ := hW
  intro z hz
  obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 U.isOpen z hz
  have hK : closedBall z (3 * (R / 4)) ⊆ points U :=
    (closedBall_subset_ball (by linarith)).trans hb
  have h := holo_ball (z₀ := z) (r := R / 4) (by positivity) hc hK hm
    (fun i => (h2 _ (isCompact_closedBall _ _) hK).2 i) hw hd
  exact (h.differentiableAt (ball_mem_nhds z (by positivity))).differentiableWithinAt

end CriticalFK.P30
