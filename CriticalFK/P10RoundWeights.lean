import CriticalFK.P10Energy
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P10
open ST2

theorem integrable_ground : Integrable ground := by
  have h : Integrable (fun z : ℂ => (1 + ‖z‖ ^ 2) ^ (- (4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by norm_num)
  have he : ground = fun z : ℂ => 4 * (1 + ‖z‖ ^ 2) ^ (- (4 : ℝ) / 2) := by
    funext z
    norm_num [ground, Real.rpow_neg, Real.rpow_natCast, div_eq_mul_inv]
  rw [he]
  exact h.const_mul 4

def rationalLinear (a b c : ℝ) (z : ℂ) : ℝ :=
  (a + b * z.re + c * z.im) / (1 + ‖z‖ ^ 2)

theorem rationalLinear_smooth (a b c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rationalLinear a b c) := by
  unfold rationalLinear
  exact ((contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)).add
    (contDiff_const.mul Complex.imCLM.contDiff)).div
      (contDiff_const.add (contDiff_norm_sq ℝ)) (fun z => by positivity)

theorem real_linear_bound (a b c : ℝ) (z : ℂ) :
    |a + b * z.re + c * z.im| ≤ |a| + (|b| + |c|) * ‖z‖ := by
  calc
    |a + b * z.re + c * z.im| ≤ |a| + |b * z.re| + |c * z.im| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |a| + |b| * ‖z‖ + |c| * ‖z‖ := by
      simp only [abs_mul]
      gcongr
      · exact Complex.abs_re_le_norm z
      · exact Complex.abs_im_le_norm z
    _ = _ := by ring

theorem rationalLinear_bound (a b c : ℝ) (z : ℂ) :
    |rationalLinear a b c z| ≤ |a| + |b| + |c| := by
  have hd : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hr : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [rationalLinear, abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  have h := real_linear_bound a b c z
  have h1 := mul_le_mul_of_nonneg_left hr (add_nonneg (abs_nonneg b) (abs_nonneg c))
  nlinarith [mul_nonneg (abs_nonneg a) (sq_nonneg ‖z‖)]

theorem rationalLinear_deriv_bound (a b c : ℝ) (z : ℂ) :
    ‖fderiv ℝ (rationalLinear a b c) z‖ ≤
      (|a| + 3 * (|b| + |c|)) / (1 + ‖z‖ ^ 2) := by
  let D := 1 + ‖z‖ ^ 2
  let N := a + b * z.re + c * z.im
  let L : ℂ →L[ℝ] ℝ := b • Complex.reCLM + c • Complex.imCLM
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : ‖L‖ ≤ |b| + |c| := by
    apply L.opNorm_le_bound (by positivity)
    intro v
    change ‖b * v.re + c * v.im‖ ≤ _
    simpa using real_linear_bound 0 b c v
  have hn : HasFDerivAt (fun v : ℂ => a + b * v.re + c * v.im) L z := by
    exact ((Complex.reCLM.hasFDerivAt.const_mul b).const_add a).add
      (Complex.imCLM.hasFDerivAt.const_mul c)
  have hd : HasFDerivAt (fun v : ℂ => 1 + ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z :=
    by simpa only [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1 : ℝ)
  have hi := (hasDerivAt_inv (ne_of_gt hD)).comp_hasFDerivAt z hd
  have hf : fderiv ℝ (rationalLinear a b c) z =
      N • (- (D ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ z)) + D⁻¹ • L := by
    exact (hn.mul hi).fderiv
  have hn' : |N| ≤ |a| + (|b| + |c|) * ‖z‖ := real_linear_bound a b c z
  have hb : ‖fderiv ℝ (rationalLinear a b c) z‖ ≤
      |N| / D ^ 2 * (2 * ‖z‖) + (|b| + |c|) / D := by
    rw [hf]
    calc
      _ ≤ ‖N • (- (D ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ z))‖ + ‖D⁻¹ • L‖ := norm_add_le _ _
      _ = |N| / D ^ 2 * (2 * ‖z‖) + D⁻¹ * ‖L‖ := by
        simp [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos hD,
          div_eq_mul_inv, mul_assoc]
      _ ≤ _ := by
        exact add_le_add le_rfl (by
          simpa only [div_eq_mul_inv, mul_comm] using
            mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hD.le))
  apply hb.trans
  change _ ≤ (|a| + 3 * (|b| + |c|)) / D
  apply (le_div_iff₀ hD).mpr
  have he : (|N| / D ^ 2 * (2 * ‖z‖) + (|b| + |c|) / D) * D =
      (2 * |N| * ‖z‖ + (|b| + |c|) * D) / D := by field_simp
  rw [he]
  apply (div_le_iff₀ hD).mpr
  have hr : 2 * ‖z‖ ≤ D := by dsimp [D]; nlinarith [sq_nonneg (‖z‖ - 1)]
  have h1 := mul_le_mul_of_nonneg_right hn' (norm_nonneg z)
  have h2 := mul_le_mul_of_nonneg_left hr (abs_nonneg a)
  dsimp [D] at *
  nlinarith [abs_nonneg b, abs_nonneg c]

def sphericalQuad (a b c d : ℂ) (z : ℂ) : ℝ :=
  (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) / (1 + ‖z‖ ^ 2)

theorem sphericalQuad_eq (a b c d : ℂ) : sphericalQuad a b c d = fun z =>
    (‖a‖ ^ 2 + ‖c‖ ^ 2) + rationalLinear
      (‖b‖ ^ 2 + ‖d‖ ^ 2 - (‖a‖ ^ 2 + ‖c‖ ^ 2))
      (2 * (a * star b + c * star d).re) (-2 * (a * star b + c * star d).im) z := by
  funext z
  unfold sphericalQuad rationalLinear
  have hd : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  field_simp
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem sphericalQuad_smooth (a b c d : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (sphericalQuad a b c d) := by
  rw [sphericalQuad_eq]
  exact contDiff_const.add (rationalLinear_smooth _ _ _)

theorem sphericalQuad_bounds (a b c d : ℂ) : ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
    (∀ z, |sphericalQuad a b c d z| ≤ M) ∧
    (∀ z, ‖fderiv ℝ (sphericalQuad a b c d) z‖ ^ 2 ≤ N * ground z) := by
  let A := ‖a‖ ^ 2 + ‖c‖ ^ 2
  let B := ‖b‖ ^ 2 + ‖d‖ ^ 2 - A
  let C := 2 * (a * star b + c * star d).re
  let D := -2 * (a * star b + c * star d).im
  let E := |B| + 3 * (|C| + |D|)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have he : sphericalQuad a b c d = fun z => A + rationalLinear B C D z := sphericalQuad_eq a b c d
  refine ⟨|A| + (|B| + |C| + |D|), E ^ 2 / 4, by positivity, by positivity, ?_, ?_⟩
  · intro z
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (rationalLinear_bound B C D z))
  · intro z
    rw [he, fderiv_const_add]
    have h := rationalLinear_deriv_bound B C D z
    have hs := (sq_le_sq₀ (norm_nonneg _) (div_nonneg hE (by positivity))).mpr h
    apply hs.trans_eq
    unfold ground
    rw [div_pow]
    ring

theorem norm_mul_sub_sq_le (p q x y : ℂ) :
    ‖p * x - q * y‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 * ‖x‖ ^ 2) + 2 * (‖q‖ ^ 2 * ‖y‖ ^ 2) := by
  have hn : ‖p * x - q * y‖ ≤ ‖p‖ * ‖x‖ + ‖q‖ * ‖y‖ := by
    simpa only [norm_mul] using norm_sub_le (p * x) (q * y)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn
  nlinarith [sq_nonneg (‖p‖ * ‖x‖ - ‖q‖ * ‖y‖)]

theorem sphericalQuad_lower (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ z, m ≤ sphericalQuad a b c d z := by
  let S := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2
  have hS : 0 < S := by
    have ha : a ≠ 0 ∨ c ≠ 0 := by
      by_contra h
      push Not at h
      simp [h.1, h.2] at hdet
    rcases ha with ha | hc
    · have hna := norm_pos_iff.mpr ha
      dsimp [S]
      positivity
    · have hnc := norm_pos_iff.mpr hc
      dsimp [S]
      positivity
  refine ⟨‖a * d - b * c‖ ^ 2 / (2 * S), by positivity, fun z => ?_⟩
  have he1 : d * (a * z + b) - b * (c * z + d) = (a * d - b * c) * z := by ring
  have he2 : a * (c * z + d) - c * (a * z + b) = a * d - b * c := by ring
  have h1 := norm_mul_sub_sq_le d b (a * z + b) (c * z + d)
  have h2 := norm_mul_sub_sq_le a c (c * z + d) (a * z + b)
  rw [he1, norm_mul, mul_pow] at h1
  rw [he2] at h2
  have ha : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg ‖c‖, sq_nonneg ‖d‖]
  have hc : ‖c‖ ^ 2 + ‖d‖ ^ 2 ≤ S := by dsimp [S]; nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  have hbound : ‖a * d - b * c‖ ^ 2 * (1 + ‖z‖ ^ 2) ≤
      2 * S * (‖a * z + b‖ ^ 2 + ‖c * z + d‖ ^ 2) := by
    calc
      _ ≤ 2 * (‖c‖ ^ 2 + ‖d‖ ^ 2) * ‖a * z + b‖ ^ 2 +
          2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖c * z + d‖ ^ 2 := by nlinarith [h1, h2]
      _ ≤ 2 * S * ‖a * z + b‖ ^ 2 + 2 * S * ‖c * z + d‖ ^ 2 := by gcongr
      _ = _ := by ring
  unfold sphericalQuad
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * S) (by positivity)).mpr
  nlinarith [hbound]

def roundInverseJacobian (a b c d : ℂ) (z : ℂ) : ℝ :=
  sphericalQuad a b c d z ^ 2 / ‖a * d - b * c‖ ^ 2

theorem roundInverseJacobian_smooth (a b c d : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (roundInverseJacobian a b c d) :=
  (sphericalQuad_smooth a b c d).pow 2 |>.div_const _

theorem roundInverseJacobian_bounds (a b c d : ℂ) (hd : a * d - b * c ≠ 0) :
    ∃ m M N : ℝ, 0 < m ∧ 0 ≤ M ∧ 0 ≤ N ∧
      (∀ z, m ≤ roundInverseJacobian a b c d z) ∧
      (∀ z, |roundInverseJacobian a b c d z| ≤ M) ∧
      (∀ z, ‖fderiv ℝ (roundInverseJacobian a b c d) z‖ ^ 2 ≤ N * ground z) := by
  obtain ⟨m, hm, hl⟩ := sphericalQuad_lower a b c d hd
  obtain ⟨M, N, hM, hN, hu, hn⟩ := sphericalQuad_bounds a b c d
  have hδ : 0 < ‖a * d - b * c‖ ^ 2 := by positivity
  let δ := ‖a * d - b * c‖ ^ 2
  refine ⟨m ^ 2 / δ, M ^ 2 / δ, 4 * M ^ 2 * N / δ ^ 2,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro z
    exact div_le_div_of_nonneg_right (sq_le_sq₀ hm.le (hm.le.trans (hl z)) |>.mpr (hl z)) hδ.le
  · intro z
    have hs : sphericalQuad a b c d z ^ 2 ≤ M ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hM).mpr (hu z)
    simpa only [roundInverseJacobian, abs_div, abs_sq, abs_of_pos hδ] using
      div_le_div_of_nonneg_right hs hδ.le
  · intro z
    let r := sphericalQuad a b c d
    have hr : DifferentiableAt ℝ r z := (sphericalQuad_smooth a b c d).differentiable (by simp) z
    have he : fderiv ℝ (roundInverseJacobian a b c d) z =
        ((2 * r z) / δ) • fderiv ℝ r z := by
      change fderiv ℝ (fun x => r x ^ 2 / δ) z = _
      have h := ((hr.hasFDerivAt.pow 2).const_mul (δ⁻¹)).fderiv
      simpa [roundInverseJacobian, r, δ, smul_smul, div_eq_mul_inv,
        mul_comm, mul_left_comm] using h
    rw [he, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
    have hs : r z ^ 2 ≤ M ^ 2 := by
      have h := (sq_le_sq₀ (abs_nonneg _) hM).mpr (hu z)
      simpa only [sq_abs] using h
    calc
      (2 * r z) ^ 2 / δ ^ 2 * ‖fderiv ℝ r z‖ ^ 2 ≤
          (4 * M ^ 2 / δ ^ 2) * (N * ground z) := by
        gcongr
        · nlinarith [hs]
        · exact hn z
      _ = _ := by ring

end CriticalFK.P10
