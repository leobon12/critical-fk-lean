import CriticalFK.P603Free
import MoT.S24N8AG

/-! P603, the Möbius maps `rootH w` of the disk onto the half-plane (`0 ↦ w`, `1 ↦ 0`): derivative, kernel, and the pinned field of the half-plane in this chart: it has
the covariance `kerD z v + p z + p v` with `p` continuous in the whole plane. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P603
open MoT MoT.S03F1 MoT.S03F3 CriticalFK.S49

/-- The denominator of `rootH w`. -/
def den (w u : ℂ) : ℂ := star w - w * u

variable {w : ℂ}

theorem w_ne (hw : 0 < w.im) : w ≠ 0 := fun h => by simp [h] at hw

theorem den_ne (hw : 0 < w.im) {u : ℂ} (hu : ‖u‖ < 1) : den w u ≠ 0 := fun h => by
  have h1 : star w = w * u := sub_eq_zero.1 h
  have h2 := congrArg norm h1
  rw [norm_star, norm_mul] at h2
  have h3 := norm_pos_iff.2 (w_ne hw)
  nlinarith

theorem den_one (hw : 0 < w.im) : den w 1 ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  simp [den] at h1
  linarith

theorem w_sub (w : ℂ) : w - star w = (2 * w.im : ℝ) * Complex.I := by
  apply Complex.ext <;> simp
  ring

theorem norm_w_sub (hw : 0 < w.im) : ‖w - star w‖ = 2 * w.im := by
  rw [w_sub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem norm_ww (w : ℂ) : ‖w * star w‖ = ‖w‖ ^ 2 := by rw [norm_mul, norm_star, sq]

theorem rootH_eq (w u : ℂ) : rootH w u = w * star w * (1 - u) / den w u := rfl

theorem rootH_sub {u v : ℂ} (hu : den w u ≠ 0) (hv : den w v ≠ 0) :
    rootH w u - rootH w v = w * star w * (w - star w) * (u - v) / (den w u * den w v) := by
  rw [rootH_eq, rootH_eq, div_sub_div _ _ hu hv]
  congr 1
  unfold den; ring

theorem rootH_star {v : ℂ} : star (rootH w v) = w * star w * (1 - star v) / (w - star w * star v) := by
  rw [rootH_eq, den]
  simp only [star_div₀, star_mul, star_sub, star_star, star_one]
  ring

theorem den_star {v : ℂ} (hv : den w v ≠ 0) : w - star w * star v ≠ 0 := by
  have := star_ne_zero.2 hv
  simpa [den, star_sub, star_mul, mul_comm] using this

theorem rootH_sub_star {u v : ℂ} (hu : den w u ≠ 0) (hv : den w v ≠ 0) :
    rootH w u - star (rootH w v) = w * star w * (w - star w) * (1 - u * star v) / (den w u * (w - star w * star v)) := by
  rw [rootH_star, rootH_eq, div_sub_div _ _ hu (den_star hv)]
  congr 1
  unfold den; ring

theorem norm_den_star (v : ℂ) : ‖w - star w * star v‖ = ‖den w v‖ := by
  rw [← norm_star (den w v)]
  congr 1
  simp [den, star_sub, star_mul, mul_comm]

theorem norm_rootH_sub (hw : 0 < w.im) {u v : ℂ} (hu : den w u ≠ 0) (hv : den w v ≠ 0) :
    ‖rootH w u - rootH w v‖ = ‖w‖ ^ 2 * (2 * w.im) * ‖u - v‖ / (‖den w u‖ * ‖den w v‖) := by
  rw [rootH_sub hu hv, norm_div, norm_mul, norm_mul, norm_ww, norm_w_sub hw, norm_mul]

theorem norm_rootH_sub_star (hw : 0 < w.im) {u v : ℂ} (hu : den w u ≠ 0) (hv : den w v ≠ 0) :
    ‖rootH w u - star (rootH w v)‖ = ‖w‖ ^ 2 * (2 * w.im) * ‖1 - u * star v‖ / (‖den w u‖ * ‖den w v‖) := by
  rw [rootH_sub_star hu hv, norm_div, norm_mul, norm_mul, norm_ww, norm_w_sub hw, norm_mul, norm_den_star]

theorem rootH_im (hw : 0 < w.im) {u : ℂ} (hu : den w u ≠ 0) :
    (rootH w u).im = ‖w‖ ^ 2 * w.im * (1 - ‖u‖ ^ 2) / ‖den w u‖ ^ 2 := by
  have h1 := rootH_sub_star hu hu
  have h2 : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    have := Complex.mul_conj w
    rw [Complex.normSq_eq_norm_sq] at this; exact this
  have h3 : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have := Complex.mul_conj u
    rw [Complex.normSq_eq_norm_sq] at this; exact this
  have h4 : den w u * (w - star w * star u) = ((‖den w u‖ ^ 2 : ℝ) : ℂ) := by
    have := Complex.mul_conj (den w u)
    rw [Complex.normSq_eq_norm_sq] at this
    rw [← this]; congr 1
    simp [den]
  rw [w_sub, h2, h3, h4, w_sub] at h1
  have h5 := congrArg Complex.im h1
  have h6 : ((‖w‖ ^ 2 : ℝ) : ℂ) * (((2 * w.im : ℝ) : ℂ) * Complex.I) * (1 - ((‖u‖ ^ 2 : ℝ) : ℂ)) / ((‖den w u‖ ^ 2 : ℝ) : ℂ) =
      ((‖w‖ ^ 2 * (2 * w.im) * (1 - ‖u‖ ^ 2) / ‖den w u‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h6, Complex.im_ofReal_mul, Complex.im_ofReal_mul] at h5
  simp only [Complex.I_im, mul_one] at h5
  rw [show ‖w‖ ^ 2 * (2 * w.im) * (1 - ‖u‖ ^ 2) / ‖den w u‖ ^ 2 = 2 * (‖w‖ ^ 2 * w.im * (1 - ‖u‖ ^ 2) / ‖den w u‖ ^ 2) by ring] at h5
  linarith

theorem rootH_deriv {u : ℂ} (hu : den w u ≠ 0) : HasDerivAt (rootH w) (w * star w * (w - star w) / den w u ^ 2) u := by
  have h1 : HasDerivAt (fun u => w * star w * (1 - u)) (w * star w * (-1)) u := ((hasDerivAt_id u).const_sub 1).const_mul _
  have h2 : HasDerivAt (den w) (-(w * 1)) u := ((hasDerivAt_id u).const_mul w).const_sub _
  refine (h1.div h2 hu).congr_deriv ?_
  congr 1
  show w * star w * (-1) * (star w - w * u) - w * star w * (1 - u) * -(w * 1) = _
  ring

theorem norm_deriv (hw : 0 < w.im) {u : ℂ} (hu : den w u ≠ 0) : ‖deriv (rootH w) u‖ = ‖w‖ ^ 2 * (2 * w.im) / ‖den w u‖ ^ 2 := by
  rw [(rootH_deriv hu).deriv, norm_div, norm_mul, norm_ww, norm_w_sub hw, norm_pow]

theorem conf_rootH (hw : 0 < w.im) : Conf (rootH w) pWin hWin := by
  have hd : ∀ u ∈ points pWin, den w u ≠ 0 := fun u hu => den_ne hw (mem_p.1 hu).2
  refine ⟨fun u hu => (rootH_deriv (hd u hu)).differentiableAt.differentiableWithinAt, fun u hu v hv h => ?_, fun u hu => ?_⟩
  · have h1 := norm_rootH_sub hw (hd u hu) (hd v hv)
    rw [show rootH w u - rootH w v = 0 from sub_eq_zero.2 h, norm_zero, eq_comm, div_eq_zero_iff] at h1
    have a := norm_pos_iff.2 (hd u hu); have b := norm_pos_iff.2 (hd v hv); have c := norm_pos_iff.2 (w_ne hw)
    rcases h1 with h1 | h1
    · have : 0 < ‖w‖ ^ 2 * (2 * w.im) := by positivity
      exact sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left this.ne'))
    · exact absurd h1 (by positivity)
  · show 0 < (rootH w u).im
    rw [rootH_im hw (hd u hu)]
    have a := norm_pos_iff.2 (hd u hu); have c := norm_pos_iff.2 (w_ne hw)
    have := mem_p.1 hu
    have : 0 < 1 - ‖u‖ ^ 2 := by nlinarith
    positivity

/-! ## The kernel -/

/-- What the chart adds to the kernel. -/
def pw (w u : ℂ) : ℝ := 2 * Real.log (max ‖den w u‖ (‖w‖ ^ 2 * ‖1 - u‖)) - Real.log (‖w‖ ^ 2 * (2 * w.im))

theorem pw_pos (hw : 0 < w.im) (u : ℂ) : 0 < max ‖den w u‖ (‖w‖ ^ 2 * ‖1 - u‖) := by
  by_cases h : u = 1
  · exact lt_max_of_lt_left (norm_pos_iff.2 (h ▸ den_one hw))
  · have := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h)); have := norm_pos_iff.2 (w_ne hw)
    exact lt_max_of_lt_right (by positivity)

theorem continuous_den (w : ℂ) : Continuous (den w) := by unfold den; fun_prop

theorem continuous_pw (hw : 0 < w.im) : Continuous (pw w) := by
  unfold pw
  refine (Continuous.log ?_ fun u => (pw_pos hw u).ne').const_mul 2 |>.sub continuous_const
  exact (continuous_den w).norm.max (by fun_prop)

theorem pw_eq (hw : 0 < w.im) {u : ℂ} (hu : den w u ≠ 0) :
    pw w u = 2 * Real.posLog ‖rootH w u‖ - Real.log ‖deriv (rootH w) u‖ := by
  have a := norm_pos_iff.2 hu; have c := norm_pos_iff.2 (w_ne hw)
  have h1 : max ‖den w u‖ (‖w‖ ^ 2 * ‖1 - u‖) = ‖den w u‖ * max 1 ‖rootH w u‖ := by
    rw [mul_max_of_nonneg _ _ a.le, mul_one, rootH_eq, norm_div, norm_mul, norm_ww]
    congr 1; field_simp
  rw [norm_deriv hw hu, Real.posLog_eq_log_max_one (norm_nonneg _), pw, h1, Real.log_mul a.ne' (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

/-- The kernel of the pinned field in the chart. -/
theorem ker_rootH (hw : 0 < w.im) {z v : ℂ} (hz : ‖z‖ < 1) (hv : ‖v‖ < 1) (h : z ≠ v) :
    pinKer kerH semi (rootH w z) (rootH w v) = kerD z v + pw w z + pw w v := by
  have dz := den_ne hw hz
  have dv := den_ne hw hv
  have a := norm_pos_iff.2 dz; have b := norm_pos_iff.2 dv; have c := norm_pos_iff.2 (w_ne hw)
  have d := norm_pos_iff.2 (sub_ne_zero.2 h)
  have e : 0 < ‖1 - z * star v‖ := norm_pos_iff.2 fun h0 => by
    have h1 : ‖z * star v‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg z, norm_nonneg v]
  rw [← S24N8A.ker_gp, pw_eq hw dz, pw_eq hw dv, norm_deriv hw dz, norm_deriv hw dv]
  unfold Anc.edgeKer S24N8A.gp kerH kerD
  rw [norm_rootH_sub hw dz dv, norm_rootH_sub_star hw dz dv]
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) d.ne', Real.log_mul (by positivity) e.ne', Real.log_mul a.ne' b.ne', Real.log_pow, Real.log_pow]
  push_cast; ring

theorem gauss_fr : IsGaussField hWin (pinKer kerH semi) S24N8A.fr := isGaussField_pin .half semi_pin.1

/-- The pinned field of the half-plane in the chart. -/
theorem gauss_chart (hw : 0 < w.im) : IsGaussField pWin (fun z v => kerD z v + pw w z + pw w v) (S24N8A.fr.map (comp pWin (rootH w))) :=
  comp_law (conf_rootH hw) (fun _ hz _ hv h => ker_rootH hw (mem_p.1 hz).2 (mem_p.1 hv).2 h) gauss_fr

/-! ## The exchange of the two fields -/

theorem kerD_bulk : (fun z w => kerD z w) = Anc.bulkKer mixK := by
  funext z w; unfold kerD Anc.bulkKer mixK; ring

theorem mix_ne {z v : ℂ} (hz : ‖z‖ < 1) (hv : ‖v‖ ≤ 1) : 1 - z * star v ≠ 0 := fun h0 => by
  have h1 : ‖z * star v‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
  rw [norm_mul, norm_star] at h1
  nlinarith [norm_nonneg z, norm_nonneg v]

theorem cont_mix : Anc.Cont2 mixK (points pWin) := by
  unfold Anc.Cont2 mixK
  refine (ContinuousOn.log (Continuous.continuousOn (by fun_prop)) fun p hp => ?_).neg
  exact (norm_pos_iff.2 (mix_ne (mem_p.1 hp.1).2 (mem_p.1 hp.2).2.le)).ne'

theorem ker_kerDp : Ker pWin (Anc.bulkKer mixK) := kerD_bulk ▸ Ker.mono p_le_d ker_kerD

theorem mass_p : ∃ ρ : Test pWin, ∫ z, ρ z = 1 := by
  let b : ContDiffBump (1 / 2 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  refine ⟨⟨b.normed volume, b.contDiff_normed, ?_, ?_⟩, b.integral_normed⟩
  · rw [HasCompactSupport, b.tsupport_normed_eq]; exact isCompact_closedBall _ _
  · rw [b.tsupport_normed_eq]
    intro z hz
    have hz' : dist z (1 / 2) ≤ 1 / 4 := hz
    rw [dist_eq_norm] at hz'
    refine mem_p.2 ⟨?_, ?_⟩
    · have := norm_sub_norm_le (1 / 2 : ℂ) z
      rw [norm_sub_rev] at this; linarith
    · have := norm_sub_norm_le z (1 / 2 : ℂ)
      linarith

/-- Averaged over all shifts, the pinned field in the chart `rootH w` is the free field of the disk with `-α p` added. -/
theorem exchange (hw : 0 < w.im) (α : ℝ) {Ψ : PField → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ u : ℝ, S03A5.ex (α * u) * ∫⁻ h, Ψ (shift (comp pWin (rootH w) h) u) ∂S24N8A.fr =
      ∫⁻ u : ℝ, S03A5.ex (α * u) * ∫⁻ h, Ψ (shift (h + regular pWin fun z => -α * pw w z) u) ∂freeP := by
  have H1 := gauss_chart hw
  have H2 : IsGaussField pWin (Anc.bulkKer mixK) freeP := kerD_bulk ▸ gauss_free
  have := renorm_bulk ker_kerDp cont_mix (continuous_pw hw).continuousOn (μ₁ := S24N8A.fr.map (comp pWin (rootH w)))
    (by rw [← kerD_bulk]; exact H1) H2 mass_p α hΨ
  rw [← this]
  refine lintegral_congr fun u => ?_
  congr 1
  exact (lintegral_map (f := fun h : PField => Ψ (shift h u)) (hΨ.comp (measurable_shift2.comp (measurable_id.prodMk measurable_const)))
    (measurable_comp (conf_rootH hw))).symm

end CriticalFK.P603
