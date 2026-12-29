import CriticalFK.P301Lines
import CriticalFK.P301Bump
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Step 4 of `FreeStrands`: the boundary test made of a function on the open strip, by an affine map of the closed strip
into the open one and a smooth cutoff. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric IGBlueprint
open scoped ENNReal

namespace CriticalFK.P301

/-- The closed strip is pushed into the open strip. -/
def shrink (η : ℝ) (w : ℂ) : ℂ := ⟨w.re, η + (1 - 2 * η / Real.pi) * w.im⟩

/-- The linear part of `shrink`. -/
def shrinkL (η : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM +
    (1 - 2 * η / Real.pi) • (Complex.imCLM.smulRight Complex.I)

theorem shrink_eq (η : ℝ) (w : ℂ) : shrink η w = shrinkL η w + ⟨0, η⟩ := by
  apply Complex.ext <;> simp [shrink, shrinkL]
  ring

theorem hasFDerivAt_shrink (η : ℝ) (w : ℂ) : HasFDerivAt (shrink η) (shrinkL η) w := by
  have h : shrink η = fun w => shrinkL η w + ⟨0, η⟩ := funext (shrink_eq η)
  rw [h]
  exact (shrinkL η).hasFDerivAt.add_const _

theorem contDiff_shrink (η : ℝ) : ContDiff ℝ 1 (shrink η) := by
  have h : shrink η = fun w => shrinkL η w + ⟨0, η⟩ := funext (shrink_eq η)
  rw [h]
  exact (shrinkL η).contDiff.add contDiff_const

theorem factor_mem {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) :
    1 / 2 ≤ 1 - 2 * η / Real.pi ∧ 1 - 2 * η / Real.pi ≤ 1 := by
  have hpi := Real.pi_pos
  constructor
  · have : 2 * η / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ hpi]; linarith
    linarith
  · have : 0 ≤ 2 * η / Real.pi := by positivity
    linarith

theorem norm_shrinkL_le {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) : ‖shrinkL η‖ ≤ 1 := by
  obtain ⟨hc, hc'⟩ := factor_mem h0 h1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
  have hre : (shrinkL η w).re = w.re := by simp [shrinkL]
  have him : (shrinkL η w).im = (1 - 2 * η / Real.pi) * w.im := by simp [shrinkL]
  rw [one_mul, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  apply Real.sqrt_le_sqrt
  have : ((1 - 2 * η / Real.pi) * w.im) ^ 2 ≤ w.im ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) hc')
  linarith

theorem shrink_im_mem {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) {y : ℝ} (hy : y ∈ Icc 0 Real.pi) :
    η + (1 - 2 * η / Real.pi) * y ∈ Icc η (Real.pi - η) := by
  have hpi := Real.pi_pos
  obtain ⟨hc, hc'⟩ := factor_mem h0 h1
  have e : (1 - 2 * η / Real.pi) * Real.pi = Real.pi - 2 * η := by field_simp
  constructor
  · nlinarith [hy.1]
  · nlinarith [mul_le_mul_of_nonneg_left hy.2 (by linarith : 0 ≤ 1 - 2 * η / Real.pi)]

theorem shrink_maps {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) :
    MapsTo (shrink η) Sclosed Sopen := by
  intro w hw
  have h := shrink_im_mem h0 h1 (y := w.im) hw
  exact ⟨h0.trans_le h.1, h.2.trans_lt (by linarith)⟩

theorem strip_sub : Sopen ⊆ Sclosed := fun _ h => ⟨h.1.le, h.2.le⟩

/-- Change of variables for the affine map. -/
theorem lintegral_shrink {η : ℝ} (h0 : 0 < η) (h1 : η ≤ Real.pi / 4) {ψ : ℂ → ℝ≥0∞}
    (hψ : Measurable (Sopen.indicator ψ)) :
    ∫⁻ w in Sopen, ψ (shrink η w) ≤ 2 * ∫⁻ w in Sopen, ψ w := by
  obtain ⟨hc, hc'⟩ := factor_mem h0 h1
  set c := 1 - 2 * η / Real.pi with hcdef
  have hm : Measurable (Sopen.indicator fun w => ψ (shrink η w)) := by
    have h := ((hψ.comp (contDiff_shrink η).continuous.measurable).indicator
      isOpen_strip.measurableSet)
    convert h using 1
    funext w
    by_cases hw : w ∈ Sopen
    · rw [indicator_of_mem hw, indicator_of_mem hw]
      exact (indicator_of_mem (shrink_maps h0 h1 (strip_sub hw)) ψ).symm
    · rw [indicator_of_notMem hw, indicator_of_notMem hw]
  rw [fubini_vert hm, fubini_vert hψ, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun x => ?_
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo 0 Real.pi)
    (f := fun y => η + c * y) (f' := fun _ => c) measurableSet_Ioo
    (fun y _ => by simpa using (((hasDerivAt_id y).const_mul c).const_add η).hasDerivWithinAt)
    (fun a _ b _ hab => by
      have : c * a = c * b := by simpa using hab
      exact mul_left_cancel₀ (by linarith : c ≠ 0) this)
    (fun y => ψ ⟨x, y⟩)
  have hsub : (fun y => η + c * y) '' Ioo 0 Real.pi ⊆ Ioo 0 Real.pi := by
    rintro _ ⟨y, hy, rfl⟩
    have h := shrink_im_mem h0 h1 (Ioo_subset_Icc_self hy)
    exact ⟨h0.trans_le h.1, h.2.trans_lt (by linarith)⟩
  have h2 : (1 : ℝ≥0∞) ≤ 2 * ENNReal.ofReal |c| := by
    rw [abs_of_pos (by linarith), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ y in Ioo 0 Real.pi, ψ (shrink η ⟨x, y⟩)
      = 1 * ∫⁻ y in Ioo 0 Real.pi, ψ ⟨x, η + c * y⟩ := by rw [one_mul]; rfl
    _ ≤ (2 * ENNReal.ofReal |c|) * ∫⁻ y in Ioo 0 Real.pi, ψ ⟨x, η + c * y⟩ := by gcongr
    _ = 2 * ∫⁻ y in Ioo 0 Real.pi, ENNReal.ofReal |c| * ψ ⟨x, η + c * y⟩ := by
        rw [mul_assoc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = 2 * ∫⁻ y in (fun y => η + c * y) '' Ioo 0 Real.pi, ψ ⟨x, y⟩ := by rw [hcv]
    _ ≤ 2 * ∫⁻ y in Ioo 0 Real.pi, ψ ⟨x, y⟩ := by gcongr

/-! ## The cutoff -/

/-- `1` up to `1`, `0` from `2` on. -/
def prof (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

theorem contDiff_prof : ContDiff ℝ 1 prof :=
  (Real.smoothTransition.contDiff (n := 1)).comp (contDiff_const.sub contDiff_id)

theorem prof_mem (t : ℝ) : 0 ≤ prof t ∧ prof t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem prof_one {t : ℝ} (h : t ≤ 1) : prof t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem prof_zero {t : ℝ} (h : 2 ≤ t) : prof t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem prof_lip : ∃ D : ℝ, 0 < D ∧ ∀ a b, |prof a - prof b| ≤ D * |a - b| := by
  have hs : HasCompactSupport (deriv prof) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 1) (b := 2)) fun t ht => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · have : prof =ᶠ[nhds t] fun _ => 1 := by
        filter_upwards [Iio_mem_nhds ht] with u hu using prof_one (le_of_lt hu)
      rw [this.deriv_eq]; simp
    · have : prof =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu using prof_zero (le_of_lt hu)
      rw [this.deriv_eq]; simp
  obtain ⟨D, hD⟩ := hs.exists_bound_of_continuous (contDiff_prof.continuous_deriv le_rfl)
  refine ⟨max D 1, lt_max_of_lt_right one_pos, fun a b => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := prof) (s := univ) (x := b) (y := a)
    (fun t _ => (contDiff_prof.differentiable one_ne_zero) t)
    (fun t _ => (hD t).trans (le_max_left D 1)) convex_univ (mem_univ _) (mem_univ _)
  simpa only [Real.norm_eq_abs] using h

/-- Distance to the bank. -/
def bdist (σ : Side) (y : ℝ) : ℝ := σ.select (Real.pi - y) y

theorem bdist_lip (σ : Side) (a b : ℝ) : |bdist σ a - bdist σ b| = |a - b| := by
  cases σ
  · have h : ∀ y, bdist .left y = Real.pi - y := fun y => by simp [bdist, Side.select]
    rw [h, h, show Real.pi - a - (Real.pi - b) = -(a - b) by ring, abs_neg]
  · have h : ∀ y, bdist .right y = y := fun y => by simp [bdist, Side.select]
    rw [h, h]

theorem mul_mem_unit {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩

theorem contDiff_bdist (σ : Side) : ContDiff ℝ 1 (bdist σ) := by
  cases σ
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

def cut (σ : Side) (N : ℝ) (w : ℂ) : ℝ :=
  prof (bdist σ w.im) * (prof (w.re - N) * prof (-w.re - N))

theorem contDiff_cut (σ : Side) (N : ℝ) : ContDiff ℝ 1 (cut σ N) := by
  have hr : ContDiff ℝ 1 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have hi : ContDiff ℝ 1 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  exact (contDiff_prof.comp ((contDiff_bdist σ).comp hi)).mul
    ((contDiff_prof.comp (hr.sub contDiff_const)).mul
      (contDiff_prof.comp (hr.neg.sub contDiff_const)))

theorem cut_mem (σ : Side) (N : ℝ) (w : ℂ) : 0 ≤ cut σ N w ∧ cut σ N w ≤ 1 := by
  exact mul_mem_unit (prof_mem (bdist σ w.im))
    (mul_mem_unit (prof_mem (w.re - N)) (prof_mem (-w.re - N)))

theorem abs_mul_sub_le {a b a' b' : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb' : 0 ≤ b' ∧ b' ≤ 1) :
    |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb'.1]
  have h1 := mul_le_mul_of_nonneg_right ha.2 (abs_nonneg (b - b'))
  have h2 := mul_le_mul_of_nonneg_left hb'.2 (abs_nonneg (a - a'))
  linarith

theorem norm_fderiv_cut {D : ℝ} (hD : 0 < D) (hl : ∀ a b, |prof a - prof b| ≤ D * |a - b|)
    (σ : Side) (N : ℝ) (w : ℂ) : ‖fderiv ℝ (cut σ N) w‖ ≤ 3 * D := by
  have hL : LipschitzWith (Real.toNNReal (3 * D)) (cut σ N) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm]
    have hre : |u.re - v.re| ≤ ‖u - v‖ := by simpa using Complex.abs_re_le_norm (u - v)
    have him : |u.im - v.im| ≤ ‖u - v‖ := by simpa using Complex.abs_im_le_norm (u - v)
    have h1 : |prof (bdist σ u.im) - prof (bdist σ v.im)| ≤ D * ‖u - v‖ := by
      refine (hl _ _).trans ?_
      rw [bdist_lip]
      exact mul_le_mul_of_nonneg_left him hD.le
    have h2 : |prof (u.re - N) - prof (v.re - N)| ≤ D * ‖u - v‖ := by
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      rwa [show u.re - N - (v.re - N) = u.re - v.re by ring]
    have h3 : |prof (-u.re - N) - prof (-v.re - N)| ≤ D * ‖u - v‖ := by
      refine (hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hD.le)
      rwa [show -u.re - N - (-v.re - N) = -(u.re - v.re) by ring, abs_neg]
    have hb : 0 ≤ prof (v.re - N) * prof (-v.re - N) ∧
        prof (v.re - N) * prof (-v.re - N) ≤ 1 := mul_mem_unit (prof_mem _) (prof_mem _)
    have h4 := abs_mul_sub_le (b := prof (u.re - N) * prof (-u.re - N))
      (a' := prof (bdist σ v.im)) (prof_mem (bdist σ u.im)) hb
    have h5 := abs_mul_sub_le (b := prof (-u.re - N)) (a' := prof (v.re - N))
      (prof_mem (u.re - N)) (prof_mem (-v.re - N))
    simp only [cut]
    linarith
  have := norm_fderiv_le_of_lipschitz ℝ hL (x₀ := w)
  rwa [Real.coe_toNNReal _ (by positivity)] at this

end CriticalFK.P301
