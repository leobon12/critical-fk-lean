import CriticalFK.P860Step
import QuantumZipper.Proofs.Complex.JSArea
import InteractingSLE.Spec.Ito.Loewner
import QuantumZipper.Proofs.RS.GenerationBasic

/-!
# P860: the size of `(G ∘ f̂_s)'(iy)` as an integral over the image of a disc

`(y|(G ∘ f̂_s)'(iy)|)^p ≤ C ∫_E (1 + |G'|²) (|f_s'| / Im f_s)^{1/64}`, `p = 2 - 1/64`, `E` the image of the disc of radius `θy` round `iy`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric QuantumZipper QuantumZipper.RS QuantumZipper.CA QuantumZipper.CA.Koebe
open scoped ENNReal

namespace CriticalFK.P860

/-- `(|f_s'(w)| / Im f_s(w))^{1/64}` -/
def crw (W : ℝ → ℝ) (s : ℝ) (w : ℂ) : ℝ := (Real.exp (logDerivFwd W s w).re / (fwdMap W s w).im) ^ (1 / 64 : ℝ)

/-- The image of the disc. -/
def dsc (W : ℝ → ℝ) (θ s y : ℝ) : Set ℂ := fwdMapInv W s '' ball ((y : ℂ) * Complex.I) (θ * y)

variable {G : ℂ → ℂ} {W : ℝ → ℝ} {θ s y : ℝ}

theorem mem_disc {z : ℂ} (hθ1 : θ ≤ 1 / 8) (hy : 0 < y) (hz : z ∈ ball ((y : ℂ) * Complex.I) (θ * y)) :
    7 / 8 * y ≤ z.im ∧ z.im ≤ 9 / 8 * y ∧ dist z ((y : ℂ) * Complex.I) ≤ y / 8 := by
  have h1 : dist z ((y : ℂ) * Complex.I) ≤ y / 8 := (mem_ball.1 hz).le.trans (by linarith [mul_le_mul_of_nonneg_right hθ1 hy.le])
  have h1' : ‖z - y * Complex.I‖ ≤ y / 8 := by rw [← dist_eq_norm]; exact h1
  have h2 := (Complex.abs_im_le_norm (z - y * Complex.I)).trans h1'
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at h2
  exact ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2], h1⟩

/-- Points of the image of the disc: the forward map brings them back. -/
theorem dsc_visit (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 ≤ s) (hθ1 : θ ≤ 1 / 8) (hy : 0 < y) {w : ℂ} (hw : w ∈ dsc W θ s y) :
    0 < w.im ∧ (∃ u, IsForwardSol W w s u) ∧ ‖fwdMap W s w - y * Complex.I‖ ≤ y / 8 := by
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨h1, -, h3⟩ := mem_disc hθ1 hy hz
  have hzH : z ∈ H := by show 0 < z.im; linarith
  refine ⟨fwdMapInv_mem_H hW hW0 hs hzH, InteractingSLE.Ito.exists_isForwardSol_of_mem hs (fwdMapInv_mem_compl_fwdHull hW hW0 hs hzH), ?_⟩
  rw [fwdMap_fwdMapInv hW hW0 hs hzH, ← dist_eq_norm]; exact h3

/-- The image of the disc under `G` is near `G(f̂_s(iy))`. -/
theorem dsc_near (hGd : DifferentiableOn ℂ G H) (hGi : InjOn G H) (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 ≤ s) (hθ1 : θ ≤ 1 / 8)
    (hy : 0 < y) {w : ℂ} (hw : w ∈ dsc W θ s y) : ‖G w - tipG G W s y‖ ≤ θ * (koebeStepConst * sizG G W s y) := by
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨h1, -, h3⟩ := mem_disc hθ1 hy hz
  have him : ((y : ℂ) * Complex.I).im = y := by simp
  have h := norm_sub_le_dist_mul_step (diffOn_FG hGd hW hW0 hs) (injOn_FG hGi hW hW0 hs) (c := (y : ℂ) * Complex.I) (w := z)
    (by rw [him]; exact hy) (by rw [him]; linarith)
  refine h.trans ?_
  have hK : 0 ≤ koebeStepConst := by linarith [one_le_koebeStepConst]
  calc _ ≤ θ * y * (koebeStepConst * ‖deriv (FG G W s) ((y : ℂ) * Complex.I)‖) := by gcongr; exact (mem_ball.1 hz).le
    _ = _ := by unfold sizG; ring

theorem measurableSet_dsc (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 ≤ s) (hθ1 : θ ≤ 1 / 8) (hy : 0 < y) :
    MeasurableSet (dsc W θ s y) := by
  have hsub : ball ((y : ℂ) * Complex.I) (θ * y) ⊆ {z : ℂ | 0 < z.im} := fun z hz => by
    have := (mem_disc hθ1 hy hz).1; show 0 < z.im; linarith
  exact measurableSet_ball.image_of_continuousOn_injOn ((differentiableOn_fwdMapInv hW hW0 hs).continuousOn.mono hsub)
    ((injOn_fwdMapInv hW hW0 hs).mono hsub)

/-- The derivatives of the forward and the inverse map. -/
theorem norm_deriv_mul (hW : Continuous W) (hW0 : W 0 = 0) (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ H) :
    Real.exp (logDerivFwd W s (fwdMapInv W s z)).re * ‖deriv (fwdMapInv W s) z‖ = 1 := by
  have h1 := FwdHolo.hasDerivAt_fwdMap hW hs (fwdMapInv_mem_compl_fwdHull hW hW0 hs hz)
  have h2 := h1.comp z (differentiableAt_fwdMapInv hW hW0 hs hz).hasDerivAt
  have h3 : (fwdMap W s ∘ fwdMapInv W s) =ᶠ[𝓝 z] id := eventually_of_mem (isOpen_H.mem_nhds hz) fun q hq =>
    fwdMap_fwdMapInv hW hW0 hs hq
  have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_id z)
  have h5 := congrArg norm h4
  rwa [norm_mul, Complex.norm_exp, norm_one] at h5

/-- **The area lemma.** -/
theorem disc_weight (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 8) : ∃ c : ℝ, 0 < c ∧ ∀ G : ℂ → ℂ, DifferentiableOn ℂ G H → InjOn G H →
    ∀ W : ℝ → ℝ, Continuous W → W 0 = 0 → ∀ s y : ℝ, 0 ≤ s → 0 < y →
      ENNReal.ofReal (c * sizG G W s y ^ (127 / 64 : ℝ)) ≤
        ∫⁻ w in dsc W θ s y, (1 + ‖deriv G w‖ₑ ^ 2) * ENNReal.ofReal (crw W s w) := by
  set K := koebeStepConst with hK
  have hK0 : 0 < K := by linarith [one_le_koebeStepConst]
  refine ⟨(K⁻¹) ^ (127 / 64 : ℝ) * (1 / 2) * (Real.pi * θ ^ 2), by have := Real.pi_pos; positivity, fun G hGd hGi W hW hW0 s y hs hy => ?_⟩
  set B := ball ((y : ℂ) * Complex.I) (θ * y) with hB
  have hsub : B ⊆ {z : ℂ | 0 < z.im} := fun z hz => by
    have := (mem_disc hθ1 hy hz).1; show 0 < z.im; linarith
  set d := ‖deriv (FG G W s) ((y : ℂ) * Complex.I)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hder : ∀ z ∈ B, HasFDerivWithinAt (fwdMapInv W s) (fderiv ℝ (fwdMapInv W s) z) B z := fun z hz =>
    ((differentiableAt_fwdMapInv hW hW0 hs (hsub hz)).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  unfold dsc
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball hder ((injOn_fwdMapInv hW hW0 hs).mono hsub)]
  have hpt : ∀ z ∈ B, ENNReal.ofReal ((K⁻¹ * d) ^ (127 / 64 : ℝ) * (1 / 2 * y ^ (-(1 / 64) : ℝ))) ≤
      ENNReal.ofReal |(fderiv ℝ (fwdMapInv W s) z).det| * ((1 + ‖deriv G (fwdMapInv W s z)‖ₑ ^ 2) * ENNReal.ofReal (crw W s (fwdMapInv W s z))) := by
    intro z hz
    have hzH : z ∈ H := hsub hz
    obtain ⟨y1, y2, y3⟩ := mem_disc hθ1 hy hz
    have hwH := fwdMapInv_mem_H hW hW0 hs hzH
    set a := ‖deriv G (fwdMapInv W s z)‖ with ha
    set b := ‖deriv (fwdMapInv W s) z‖ with hb
    have ha0 : 0 ≤ a := norm_nonneg _
    have hbe := norm_deriv_mul hW hW0 hs hzH
    rw [← hb] at hbe
    have hb0 : 0 < b := by
      rcases (norm_nonneg (deriv (fwdMapInv W s) z)).eq_or_lt with h | h
      · rw [← hb] at h; rw [← h] at hbe; simp at hbe
      · exact h
    have hz0 : 0 < z.im := hzH
    have him : ((y : ℂ) * Complex.I).im = y := by simp
    have hab : ‖deriv (FG G W s) z‖ = a * b := by
      have h1 : HasDerivAt (FG G W s) (deriv G (fwdMapInv W s z) * deriv (fwdMapInv W s) z) z :=
        ((hGd _ hwH).differentiableAt (isOpen_H.mem_nhds hwH)).hasDerivAt.comp z (differentiableAt_fwdMapInv hW hW0 hs hzH).hasDerivAt
      rw [h1.deriv, norm_mul]
    have hkd : K⁻¹ * d ≤ a * b := by
      have h1 := (deriv_ratio_le (diffOn_FG hGd hW hW0 hs) (injOn_FG hGi hW hW0 hs) (z := (y : ℂ) * Complex.I) (w := z)
        (by rw [him]; exact hy) (by rw [him]; linarith)).2
      rw [hab] at h1
      rw [inv_mul_le_iff₀ hK0]; exact h1
    have hcr : crw W s (fwdMapInv W s z) = (b * z.im) ^ (-(1 / 64) : ℝ) := by
      unfold crw
      rw [fwdMap_fwdMapInv hW hW0 hs hzH, eq_inv_of_mul_eq_one_left hbe, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
      congr 1; field_simp
    have hdet : ENNReal.ofReal |(fderiv ℝ (fwdMapInv W s) z).det| = ENNReal.ofReal (b ^ 2) := by
      rw [abs_det_fderiv_eq_normSq (differentiableAt_fwdMapInv hW hW0 hs hzH)]
    have hG2 : (1 : ℝ≥0∞) + ‖deriv G (fwdMapInv W s z)‖ₑ ^ 2 = ENNReal.ofReal (1 + a ^ 2) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow ha0, ha, ofReal_norm]
    rw [hdet, hG2, hcr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hap : a ^ (127 / 64 : ℝ) ≤ 1 + a ^ 2 := by
      rcases le_total a 1 with h | h
      · exact (Real.rpow_le_one ha0 h (by norm_num)).trans (by nlinarith [sq_nonneg a])
      · have := Real.rpow_le_rpow_of_exponent_le h (show (127 / 64 : ℝ) ≤ 2 by norm_num)
        rw [Real.rpow_two] at this; linarith
    have hyz : 1 / 2 * y ^ (-(1 / 64) : ℝ) ≤ z.im ^ (-(1 / 64) : ℝ) := by
      have h1 : (2 * y) ^ (-(1 / 64) : ℝ) ≤ z.im ^ (-(1 / 64) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hz0 (by linarith) (by norm_num)
      refine le_trans ?_ h1
      rw [Real.mul_rpow (by norm_num) hy.le]
      have h2 : (1 / 2 : ℝ) ≤ 2 ^ (-(1 / 64) : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show (-1 : ℝ) ≤ -(1 / 64) by norm_num)
        rw [Real.rpow_neg_one] at this; linarith
      gcongr
    have hbb : b ^ 2 * b ^ (-(1 / 64) : ℝ) = b ^ (127 / 64 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hb0]; norm_num
    calc (K⁻¹ * d) ^ (127 / 64 : ℝ) * (1 / 2 * y ^ (-(1 / 64) : ℝ))
        ≤ (a * b) ^ (127 / 64 : ℝ) * z.im ^ (-(1 / 64) : ℝ) := by gcongr
      _ = a ^ (127 / 64 : ℝ) * (b ^ (127 / 64 : ℝ) * z.im ^ (-(1 / 64) : ℝ)) := by rw [Real.mul_rpow ha0 hb0.le]; ring
      _ ≤ (1 + a ^ 2) * (b ^ (127 / 64 : ℝ) * z.im ^ (-(1 / 64) : ℝ)) := by gcongr
      _ = b ^ 2 * ((1 + a ^ 2) * (b * z.im) ^ (-(1 / 64) : ℝ)) := by
          rw [Real.mul_rpow hb0.le hz0.le, ← hbb]; ring
  refine le_trans ?_ (setLIntegral_mono' measurableSet_ball hpt)
  rw [setLIntegral_const, Complex.volume_ball, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold sizG
  rw [← hd, Real.mul_rpow hy.le hd0, Real.mul_rpow (by positivity) hd0, NNReal.coe_real_pi]
  have e : y ^ (127 / 64 : ℝ) = y ^ (-(1 / 64) : ℝ) * y ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_add hy]; norm_num
  rw [e]; ring

end CriticalFK.P860
