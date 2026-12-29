import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Complex.Conformal

/-! P30: smooth kernels on the plane. The integral of `f` against the derivative of a kernel which
shrinks to a point recovers the derivative of `f` at every point of differentiability. -/

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped Convolution
namespace CriticalFK.P30

/-- The kernel of size `s`. -/
def bmp (s : ℝ) (hs : 0 < s) : ContDiffBump (0 : ℂ) := ⟨s, 2 * s, hs, by linarith⟩

def ker (s : ℝ) (hs : 0 < s) : ℂ → ℝ := (bmp s hs).normed volume

section
variable {s : ℝ} (hs : 0 < s)

theorem ker_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ker s hs) :=
  (bmp s hs).contDiff_normed

theorem ker_supp : HasCompactSupport (ker s hs) := (bmp s hs).hasCompactSupport_normed

theorem ker_tsupp : tsupport (ker s hs) = closedBall 0 (2 * s) := (bmp s hs).tsupport_normed_eq

theorem ker_int : ∫ x, ker s hs x = 1 := (bmp s hs).integral_normed

theorem ker_diff : Differentiable ℝ (ker s hs) := (ker_smooth hs).differentiable (by simp)

theorem ker_fd_cont : Continuous (fderiv ℝ (ker s hs)) :=
  (ker_smooth hs).continuous_fderiv (by simp)

theorem ker_zero {x : ℂ} (hx : 2 * s < ‖x‖) : ker s hs x = 0 ∧ fderiv ℝ (ker s hs) x = 0 := by
  have h : x ∉ tsupport (ker s hs) := by
    rw [ker_tsupp, mem_closedBall_zero_iff]; exact not_le.2 hx
  exact ⟨image_eq_zero_of_notMem_tsupport h,
    image_eq_zero_of_notMem_tsupport fun h' => h (tsupport_fderiv_subset ℝ h')⟩

theorem ker_scale (x : ℂ) : ker s hs x = (s ^ 2)⁻¹ * ker 1 one_pos (s⁻¹ • x) := by
  have h1 : ∀ x, bmp s hs x = bmp 1 one_pos (s⁻¹ • x) := fun x => by
    rw [ContDiffBump.apply, ContDiffBump.apply]
    simp only [bmp]
    rw [sub_zero, sub_zero, inv_one, one_smul, mul_div_assoc, div_self hs.ne', div_one, mul_one]
  have h2 : ∫ x, bmp s hs x = s ^ 2 * ∫ x, bmp 1 one_pos x := by
    simp only [h1]
    rw [Measure.integral_comp_inv_smul_of_nonneg _ _ hs.le, Complex.finrank_real_complex,
      smul_eq_mul]
  rw [ker, ker, ContDiffBump.normed_def, ContDiffBump.normed_def, h1 x, h2]
  field_simp

end

theorem ker_bound : ∃ C, 0 ≤ C ∧ ∀ (s : ℝ) (hs : 0 < s) (x : ℂ),
    ‖fderiv ℝ (ker s hs) x‖ ≤ C / s ^ 3 := by
  obtain ⟨C, hC⟩ := ((ker_supp one_pos).fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (ker_fd_cont one_pos)
  refine ⟨C, (norm_nonneg _).trans (hC 0), fun s hs x => ?_⟩
  have h1 : HasFDerivAt (fun x : ℂ => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id x).const_smul s⁻¹
  have h2 := ((ker_diff one_pos (s⁻¹ • x)).hasFDerivAt.comp x h1).const_mul (s ^ 2)⁻¹
  have h3 : HasFDerivAt (ker s hs) ((s ^ 2)⁻¹ • (fderiv ℝ (ker 1 one_pos) (s⁻¹ • x)).comp
      (s⁻¹ • ContinuousLinearMap.id ℝ ℂ)) x :=
    h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ker_scale hs y)
  rw [h3.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (s ^ 2)⁻¹ * (s⁻¹ * ‖fderiv ℝ (ker 1 one_pos) (s⁻¹ • x)‖) ≤ (s ^ 2)⁻¹ * (s⁻¹ * C) := by
        gcongr; exact hC _
    _ = C / s ^ 3 := by field_simp

section
variable {s : ℝ} (hs : 0 < s)

theorem hasFDerivAt_ker_sub (z w : ℂ) : HasFDerivAt (fun w => ker s hs (z - w))
    (-(fderiv ℝ (ker s hs) (z - w))) w := by
  have h1 : HasFDerivAt (fun y : ℂ => z - y) (-ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).const_sub z
  have h2 := (ker_diff hs (z - w)).hasFDerivAt.comp w h1
  refine h2.congr_fderiv ?_
  ext; simp

theorem supp_sub {G : Type*} [Zero G] {F : ℂ → G} (hF : HasCompactSupport F) (z : ℂ) :
    HasCompactSupport fun w => F (z - w) := hF.comp_homeomorph (Homeomorph.subLeft z)

/-- Against an affine function the derivative of the kernel gives the slope. -/
theorem ker_affine (z c e : ℂ) (A : ℂ →L[ℝ] ℂ) :
    ∫ w, fderiv ℝ (ker s hs) (z - w) e • (c + A (w - z)) = A e := by
  let l : ℂ → ℂ := fun w => c + A (w - z)
  have hl : ∀ w, HasFDerivAt l A w := fun w => by
    have := (A.hasFDerivAt (x := w - z)).comp w ((hasFDerivAt_id w).sub_const z)
    have := this.const_add c
    refine this.congr_fderiv ?_
    ext; simp
  have hlc : Continuous l := by fun_prop
  have hfc : Continuous fun w => fderiv ℝ (ker s hs) (z - w) e :=
    ((ker_fd_cont hs).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hkc : Continuous fun w => ker s hs (z - w) :=
    (ker_diff hs).continuous.comp (continuous_const.sub continuous_id)
  have hks := supp_sub (ker_supp hs) z
  have hfs : HasCompactSupport fun w => fderiv ℝ (ker s hs) (z - w) e := by
    refine (supp_sub ((ker_supp hs).fderiv (𝕜 := ℝ)) z).mono fun w hw h => hw ?_
    simp only at h ⊢; rw [h]; rfl
  have hfd : ∀ w, fderiv ℝ (fun w => ker s hs (z - w)) w e = -(fderiv ℝ (ker s hs) (z - w) e) :=
    fun w => by rw [(hasFDerivAt_ker_sub hs z w).fderiv]; rfl
  have main := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure ℂ))
    (f := fun w => ker s hs (z - w)) (g := l) (v := e)
    (by
      simp only [hfd]
      exact (hfc.neg.smul hlc).integrable_of_hasCompactSupport (hfs.neg.smul_right))
    (by
      simp only [fun w => (hl w).fderiv]
      exact (hkc.smul continuous_const).integrable_of_hasCompactSupport hks.smul_right)
    ((hkc.smul hlc).integrable_of_hasCompactSupport hks.smul_right)
    (fun w _ => (hasFDerivAt_ker_sub hs z w).differentiableAt)
    (fun w _ => (hl w).differentiableAt)
  simp only [hfd, fun w => (hl w).fderiv, neg_smul, integral_neg, neg_neg] at main
  rw [← main, integral_smul_const, integral_sub_left_eq_self (fun w => ker s hs w) volume z,
    ker_int, one_smul]

end

/-- **The classical derivative from kernels.** -/
theorem tendsto_ker_deriv {F : ℂ → ℂ} {z : ℂ} {A : ℂ →L[ℝ] ℂ} (hF : LocallyIntegrable F volume)
    (h : HasFDerivAt F A z) (e : ℂ) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, fderiv ℝ (ker (s n) (hs n)) (z - w) e • F w) atTop (𝓝 (A e)) := by
  obtain ⟨C, hC0, hC⟩ := ker_bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M := C * ‖e‖ * (8 * Real.pi) with hM
  have hM0 : 0 ≤ M := by positivity
  have hη : 0 < ε / (M + 1) := by positivity
  have h1 := h.isLittleO.def hη
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs0.eventually (gt_mem_nhds (show 0 < δ / 3 by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  have hsn := hs n
  have hlt := hN n hn
  set t := s n
  have hfc : Continuous fun w => fderiv ℝ (ker t hsn) (z - w) e :=
    ((ker_fd_cont hsn).comp (continuous_const.sub continuous_id)).clm_apply continuous_const
  have hfs : HasCompactSupport fun w => fderiv ℝ (ker t hsn) (z - w) e := by
    refine (supp_sub ((ker_supp hsn).fderiv (𝕜 := ℝ)) z).mono fun w hw h => hw ?_
    simp only at h ⊢; rw [h]; rfl
  have i1 : Integrable fun w => fderiv ℝ (ker t hsn) (z - w) e • F w :=
    hF.integrable_smul_left_of_hasCompactSupport hfc hfs
  have i2 : Integrable fun w => fderiv ℝ (ker t hsn) (z - w) e • (F z + A (w - z)) :=
    (hfc.smul (by fun_prop)).integrable_of_hasCompactSupport hfs.smul_right
  rw [dist_eq_norm, ← ker_affine hsn z (F z) e A, ← integral_sub i1 i2]
  have hz : ∀ w, w ∉ closedBall z (2 * t) → fderiv ℝ (ker t hsn) (z - w) e • F w -
      fderiv ℝ (ker t hsn) (z - w) e • (F z + A (w - z)) = 0 := fun w hw => by
    rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at hw
    rw [(ker_zero hsn hw).2]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hvol : volume.real (closedBall z (2 * t)) = 4 * Real.pi * t ^ 2 := by
    rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity)]
    simp; ring
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
    (s := closedBall z (2 * t)) (C := C / t ^ 3 * ‖e‖ * (ε / (M + 1) * (2 * t)))
    (f := fun w => fderiv ℝ (ker t hsn) (z - w) e • F w -
      fderiv ℝ (ker t hsn) (z - w) e • (F z + A (w - z)))
    (isCompact_closedBall _ _).measure_lt_top (fun w hw => by
      rw [← smul_sub, norm_smul]
      have hw' : dist w z ≤ 2 * t := hw
      have a1 := h2 w (by rw [mem_ball]; linarith)
      have a2 : F w - (F z + A (w - z)) = F w - F z - A (w - z) := by abel
      rw [a2]
      rw [dist_eq_norm] at hw'
      refine mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (a1.trans ?_)
        (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (hC t hsn _) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left hw' hη.le)
  refine h3.trans_lt ?_
  rw [hvol]
  have e1 : C / t ^ 3 * ‖e‖ * (ε / (M + 1) * (2 * t)) * (4 * Real.pi * t ^ 2) =
      ε * (M / (M + 1)) := by rw [hM]; field_simp; ring
  rw [e1]
  have : M / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith

end CriticalFK.P30
