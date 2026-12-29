import CriticalFK.P1167Defs
import CriticalFK.P205Polar

/-! P1224: the sleeve density read through a Möbius map of the half-plane onto the disc.
In the variables `z` and `im z / w` it is one fixed smooth function, so its mixed derivative
costs only two powers of the width. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped ContDiff
namespace CriticalFK.P1224
open S10 P205 P1167

/-- A function `w⁻¹ F (z, im z / w)` has mixed derivative at most `C w ^ (-2)`. -/
theorem mixed_bound {Ω K : Set ℂ} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {F : ℂ × ℝ → ℝ} (hF : ∀ p : ℂ × ℝ, p.1 ∈ Ω → ContDiffAt ℝ ∞ F p) (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ), 0 < w → w ≤ 1 → ∀ χ : ℂ → ℝ,
      (∀ z ∈ Ω, χ z = w⁻¹ * F (z, w⁻¹ * z.im)) →
      tsupport χ ⊆ {z | z ∈ K ∧ 0 ≤ z.im ∧ z.im ≤ N * w} →
      ∀ z, |mixed χ z| ≤ C * (w ^ 2)⁻¹ := by
  let G : ℂ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0)
  have hG : ∀ p : ℂ × ℝ, p.1 ∈ Ω → ContDiffAt ℝ ∞ G p := fun p hp =>
    ((hF p hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hc : ContinuousOn (fun p => fderiv ℝ G p) (K ×ˢ Icc 0 N) := fun p hp =>
    ((hG p (hKΩ hp.1)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max C 0, le_max_right _ _, fun w hw hw1 χ hχ hs z => ?_⟩
  have hR : 0 ≤ max C 0 * (w ^ 2)⁻¹ := mul_nonneg (le_max_right _ _) (by positivity)
  by_cases hz : z ∈ tsupport χ
  swap
  · have h0 : χ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have h1 : (fun u => fderiv ℝ χ u 1) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0.eventuallyEq_nhds] with u hu
      rw [hu.fderiv_eq]; simp
    unfold mixed
    rw [h1.fderiv_eq]
    simpa using hR
  obtain ⟨hzK, hz0, hzN⟩ := hs hz
  have hzΩ := hKΩ hzK
  let L : ℂ →L[ℝ] ℂ × ℝ := (ContinuousLinearMap.id ℝ ℂ).prod (w⁻¹ • Complex.imCLM)
  have hL : ∀ u : ℂ, L u = (u, w⁻¹ * u.im) := fun u => rfl
  have h1 : (fun u => fderiv ℝ χ u 1) =ᶠ[𝓝 z] fun u => w⁻¹ * G (L u) := by
    filter_upwards [hΩ.mem_nhds hzΩ] with u hu
    have he : χ =ᶠ[𝓝 u] fun v => w⁻¹ * F (L v) := by
      filter_upwards [hΩ.mem_nhds hu] with v hv using hχ v hv
    have hd : HasFDerivAt (fun v => w⁻¹ * F (L v)) (w⁻¹ • (fderiv ℝ F (L u)).comp L) u :=
      ((((hF (L u) hu).differentiableAt (by simp)).hasFDerivAt).comp u L.hasFDerivAt).const_mul _
    rw [he.fderiv_eq, hd.fderiv]
    simp [G, hL]
  have hd : HasFDerivAt (fun u => w⁻¹ * G (L u)) (w⁻¹ • (fderiv ℝ G (L z)).comp L) z :=
    ((((hG (L z) hzΩ).differentiableAt (by simp)).hasFDerivAt).comp z L.hasFDerivAt).const_mul _
  unfold mixed
  rw [h1.fderiv_eq, hd.fderiv]
  have hb := hC (L z) ⟨hzK, by
    rw [hL]; exact mul_nonneg (inv_pos.2 hw).le hz0, by
    rw [hL]; show w⁻¹ * z.im ≤ N; rw [inv_mul_le_iff₀ hw]; linarith⟩
  have hI : ‖L Complex.I‖ ≤ w⁻¹ := by
    rw [hL, Prod.norm_def]
    refine max_le ?_ ?_
    · simpa using (one_le_inv₀ hw).2 hw1
    · simp [abs_of_pos hw]
  have h2 : |fderiv ℝ G (L z) (L Complex.I)| ≤ max C 0 * w⁻¹ :=
    ((fderiv ℝ G (L z)).le_opNorm _).trans
      (mul_le_mul (hb.trans (le_max_left _ _)) hI (norm_nonneg _) (le_max_right _ _))
  calc |(w⁻¹ • (fderiv ℝ G (L z)).comp L) Complex.I|
      = w⁻¹ * |fderiv ℝ G (L z) (L Complex.I)| := by
        simp [abs_mul, abs_of_pos hw]
    _ ≤ w⁻¹ * (max C 0 * w⁻¹) := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hw).le
    _ = max C 0 * (w ^ 2)⁻¹ := by rw [sq, mul_inv]; ring

/-- The Möbius map of the half-plane onto the disc which sends `ζ` to the centre and
infinity to `-1`. -/
def mu (ζ z : ℂ) : ℂ := -(z - ζ) / (z - star ζ)

/-- The square of the size of the derivative. -/
def jac (ζ z : ℂ) : ℝ := (2 * ζ.im) ^ 2 / (‖z - star ζ‖ ^ 2) ^ 2

/-- The distance to the circle divided by the height. -/
def slope (ζ z : ℂ) : ℝ := 4 * ζ.im / (‖z - star ζ‖ ^ 2 * (1 + ‖mu ζ z‖))

/-- The fixed smooth function. -/
def body (ζ : ℂ) (ψ : ℝ → ℝ) (p : ℂ × ℝ) : ℝ :=
  prof (p.2 * slope ζ p.1 - 1) * (ψ (mu ζ p.1).arg / ‖mu ζ p.1‖ * jac ζ p.1)

variable {ζ z : ℂ}

theorem sub_star : ζ - star ζ = ((2 * ζ.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> (simp; try ring)

theorem norm_sub_star (hζ : 0 < ζ.im) : ‖ζ - star ζ‖ = 2 * ζ.im := by
  rw [sub_star, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem mu_ne (h : z ≠ ζ) (h' : z ≠ star ζ) : mu ζ z ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (sub_ne_zero.2 h)) (sub_ne_zero.2 h')

theorem hasDerivAt_mu (h' : z ≠ star ζ) :
    HasDerivAt (mu ζ) (-(ζ - star ζ) / (z - star ζ) ^ 2) z := by
  have h : HasDerivAt (mu ζ) ((-1 * (z - star ζ) - -(z - ζ) * 1) / (z - star ζ) ^ 2) z :=
    (((hasDerivAt_id z).sub_const ζ).neg).div ((hasDerivAt_id z).sub_const (star ζ))
      (sub_ne_zero.2 h')
  rwa [show -1 * (z - star ζ) - -(z - ζ) * 1 = -(ζ - star ζ) by ring] at h

theorem norm_deriv_mu (hζ : 0 < ζ.im) (h' : z ≠ star ζ) : ‖deriv (mu ζ) z‖ ^ 2 = jac ζ z := by
  rw [(hasDerivAt_mu h').deriv, norm_div, norm_neg, norm_sub_star hζ, norm_pow, div_pow]
  rfl

theorem one_add_mu (h' : z ≠ star ζ) : 1 + mu ζ z = (ζ - star ζ) / (z - star ζ) := by
  have := sub_ne_zero.2 h'
  unfold mu
  rw [eq_div_iff this, add_mul, div_mul_cancel₀ _ this]
  ring

/-- The distance to the circle vanishes exactly to first order at the real line. -/
theorem one_sub_norm_mu (h' : z ≠ star ζ) : 1 - ‖mu ζ z‖ = z.im * slope ζ z := by
  have h0 : 0 < ‖z - star ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 h')
  have h1 : ‖z - star ζ‖ ^ 2 - ‖z - ζ‖ ^ 2 = 4 * ζ.im * z.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp
    ring
  have h2 : ‖mu ζ z‖ * ‖z - star ζ‖ = ‖z - ζ‖ := by
    unfold mu; rw [norm_div, norm_neg, div_mul_cancel₀ _ h0.ne']
  have h3 : 0 < 1 + ‖mu ζ z‖ := by positivity
  unfold slope
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  rw [← h2] at h1
  linear_combination h1

theorem body_smooth {ψ : ℝ → ℝ} (hψ : AngularTest ψ) (p : ℂ × ℝ)
    (hp : p.1 ∈ {z : ℂ | z ≠ ζ ∧ z ≠ star ζ}) : ContDiffAt ℝ ∞ (body ζ ψ) p := by
  obtain ⟨h1, h2⟩ := hp
  have hm := mu_ne h1 h2
  have hd := sub_ne_zero.2 h2
  have hmu : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => mu ζ p.1) p :=
    (((contDiffAt_fst.sub contDiffAt_const).neg).mul
      ((contDiffAt_fst.sub contDiffAt_const).inv hd)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => div_eq_mul_inv _ _)
  have hnm : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖mu ζ p.1‖) p := hmu.norm ℝ hm
  have hnd : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1 - star ζ‖ ^ 2) p :=
    ((contDiffAt_fst.sub contDiffAt_const).norm ℝ hd).pow 2
  have hnd0 : ‖p.1 - star ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hd)
  have hr : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => slope ζ p.1) p :=
    contDiffAt_const.div (hnd.mul (contDiffAt_const.add hnm))
      (mul_ne_zero hnd0 (by positivity))
  have hj : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => jac ζ p.1) p :=
    contDiffAt_const.div (hnd.pow 2) (pow_ne_zero 2 hnd0)
  have ha : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ψ (mu ζ p.1).arg) p :=
    ContDiffAt.comp (g := fun w : ℂ => ψ w.arg) p (arg_smooth hψ hm) hmu
  have hp : ContDiff ℝ ∞ prof := bump_smooth.div_const _
  exact (hp.contDiffAt.comp p ((contDiffAt_snd.mul hr).sub contDiffAt_const)).mul
    ((ha.div hnm (norm_ne_zero_iff.2 hm)).mul hj)

/-- The pulled density is `w⁻¹ * body (z, im z / w)`. -/
theorem density_body (hζ : 0 < ζ.im) (h' : z ≠ star ζ) (n : ℕ) (ψ : ℝ → ℝ) :
    sleeveDensity n ψ (mu ζ z) * ‖deriv (mu ζ) z‖ ^ 2 =
      (sleeveWidth n)⁻¹ * body ζ ψ (z, (sleeveWidth n)⁻¹ * z.im) := by
  rw [norm_deriv_mu hζ h']
  unfold sleeveDensity body prof
  rw [one_sub_norm_mu h', show z.im * slope ζ z / sleeveWidth n =
    (sleeveWidth n)⁻¹ * z.im * slope ζ z by ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem slope_nonneg (hζ : 0 < ζ.im) : 0 ≤ slope ζ z := by unfold slope; positivity

theorem body_low (hζ : 0 < ζ.im) (ψ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) : body ζ ψ (z, t) = 0 := by
  unfold body
  rw [prof_zero, zero_mul]
  intro h
  have := mul_nonpos_of_nonpos_of_nonneg ht (slope_nonneg (z := z) hζ)
  have := h.1
  simp only at this
  linarith

/-- Where a density with angles in the right half-disc does not vanish. -/
theorem density_box (hζ : 0 < ζ.im) (hz : 0 < z.im) {n : ℕ} {ψ : ℝ → ℝ}
    (hψ : ∀ t, ψ t ≠ 0 → |t| ≤ Real.pi / 2) (h : sleeveDensity n ψ (mu ζ z) ≠ 0) :
    |z.re| ≤ |ζ.re| + 2 * ζ.im ∧ z.im ≤ 4 * ζ.im * sleeveWidth n := by
  have h' : z ≠ star ζ := by
    rintro rfl
    simp at hz
    linarith
  have hs : 1 - 2 * sleeveWidth n < ‖mu ζ z‖ ∧ ‖mu ζ z‖ < 1 - sleeveWidth n := by
    by_contra hc; exact h (density_zero hc)
  have hw := width_pos n
  have ha : ψ (mu ζ z).arg ≠ 0 := fun h0 => h (by unfold sleeveDensity; rw [h0]; simp)
  have hre : 0 ≤ (mu ζ z).re := Complex.abs_arg_le_pi_div_two_iff.1 (hψ _ ha)
  have h1 : 1 ≤ ‖1 + mu ζ z‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simpa using hre
  have h0 : 0 < ‖z - star ζ‖ := norm_pos_iff.2 (sub_ne_zero.2 h')
  have h2 : ‖z - star ζ‖ ≤ 2 * ζ.im := by
    rw [one_add_mu h', norm_div, norm_sub_star hζ, one_le_div h0] at h1
    exact h1
  constructor
  · have h3 := (Complex.abs_re_le_norm (z - star ζ)).trans h2
    have h4 : (z - star ζ).re = z.re - ζ.re := by simp
    rw [h4] at h3
    have := abs_sub_abs_le_abs_sub z.re ζ.re
    linarith
  · have h5 : (2 * ζ.im)⁻¹ ≤ slope ζ z := by
      unfold slope
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : ‖z - star ζ‖ ^ 2 ≤ (2 * ζ.im) ^ 2 := pow_le_pow_left₀ h0.le h2 2
      have h7 : ‖z - star ζ‖ ^ 2 * (1 + ‖mu ζ z‖) ≤ (2 * ζ.im) ^ 2 * 2 :=
        mul_le_mul h6 (by linarith) (by positivity) (by positivity)
      linarith
    have h8 := one_sub_norm_mu h'
    have h9 : z.im * (2 * ζ.im)⁻¹ ≤ 2 * sleeveWidth n :=
      (mul_le_mul_of_nonneg_left h5 hz.le).trans (by linarith)
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h9
    linarith

end CriticalFK.P1224
