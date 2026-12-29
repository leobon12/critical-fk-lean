import CriticalFK.F02Domain
import CriticalFK.F02Primitives
import Mathlib.Analysis.Complex.Convex

/-! The indented disc is covered by two convex circular caps. This gives
global primitives without assuming a contour-deformation principle. -/

noncomputable section

open Complex Set Metric

namespace CriticalFK.F02

def tiltedCap (R s t : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ s * z.re + t * z.im < s}

theorem isOpen_tiltedCap (R s t : ℝ) : IsOpen (tiltedCap R s t) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt ((continuous_const.mul continuous_re).add
      (continuous_const.mul continuous_im)) continuous_const)

theorem convex_tiltedCap (R s t : ℝ) : Convex ℝ (tiltedCap R s t) := by
  have hlin : IsLinearMap ℝ (fun z : ℂ => s * z.re + t * z.im) := by
    constructor
    · intro x y
      simp only [add_re, add_im]
      ring
    · intro a x
      simp only [smul_re, smul_im, smul_eq_mul]
      ring
  simpa only [tiltedCap, ball, dist_zero_right, mem_setOf_eq, setOf_and] using
    (convex_ball (0 : ℂ) R).inter (convex_halfSpace_lt hlin s)

theorem sector_iff_halfplanes {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (w : ℂ) :
    (w ≠ 0 ∧ |arg w| < Real.pi - θ) ↔
      0 < Real.sin θ * w.re + Real.cos θ * |w.im| := by
  have hid : Real.sin (θ + |arg w|) * ‖w‖ =
      Real.sin θ * w.re + Real.cos θ * |w.im| := by
    rw [Real.sin_add, Real.cos_abs,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (abs_arg_le_pi w)]
    have hc := norm_mul_cos_arg w
    have hs : ‖w‖ * |Real.sin (arg w)| = |w.im| := by
      rw [← abs_of_nonneg (norm_nonneg w), ← abs_mul, norm_mul_sin_arg]
    calc
      _ = Real.sin θ * (‖w‖ * Real.cos (arg w)) +
          Real.cos θ * (‖w‖ * |Real.sin (arg w)|) := by ring
      _ = _ := by rw [hc, hs]
  constructor
  · rintro ⟨hw, ha⟩
    rw [← hid]
    exact mul_pos (Real.sin_pos_of_pos_of_lt_pi
      (by linarith [abs_nonneg (arg w)]) (by linarith)) (norm_pos_iff.mpr hw)
  · intro h
    have hw : w ≠ 0 := by
      intro hw
      simp [hw] at h
    have hs : 0 < Real.sin (θ + |arg w|) :=
      (mul_pos_iff_of_pos_right (norm_pos_iff.mpr hw)).mp (hid.symm ▸ h)
    refine ⟨hw, ?_⟩
    by_contra ha
    have hnp := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ θ + |arg w| - Real.pi by linarith)
      (show θ + |arg w| - Real.pi ≤ Real.pi by
        linarith [abs_arg_le_pi w, Real.pi_pos])
    rw [Real.sin_sub_pi] at hnp
    linarith

theorem deltaDomain_eq_tiltedCaps {R θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ < Real.pi / 2) :
    deltaDomain R θ = tiltedCap R (Real.sin θ) (Real.cos θ) ∪
      tiltedCap R (Real.sin θ) (-Real.cos θ) := by
  ext z
  have hc : 0 ≤ Real.cos θ :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩).le
  have hs := sector_iff_halfplanes hθ hθ' (1 - z)
  have hne : z ≠ 1 ↔ 1 - z ≠ 0 := by rw [sub_ne_zero, ne_comm]
  simp only [deltaDomain, tiltedCap, mem_setOf_eq, mem_union, hne, hs,
    sub_re, one_re, sub_im, one_im, zero_sub, abs_neg, neg_mul]
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg hi]
    constructor
    · rintro ⟨hz, hh⟩
      exact Or.inr ⟨hz, by nlinarith⟩
    · rintro (⟨hz, hh⟩ | ⟨hz, hh⟩)
      · exact ⟨hz, by nlinarith [mul_nonneg hc hi]⟩
      · exact ⟨hz, by nlinarith⟩
  · rw [abs_of_neg (lt_of_not_ge hi)]
    constructor
    · rintro ⟨hz, hh⟩
      exact Or.inl ⟨hz, by nlinarith⟩
    · rintro (⟨hz, hh⟩ | ⟨hz, hh⟩)
      · exact ⟨hz, by nlinarith⟩
      · exact ⟨hz, by nlinarith [mul_nonpos_of_nonneg_of_nonpos hc (le_of_not_ge hi)]⟩

theorem exists_primitive_deltaDomain {f : ℂ → ℂ} {R θ : ℝ}
    (hR : 1 < R) (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R θ)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ deltaDomain R θ, HasDerivAt F (f z) z := by
  rw [deltaDomain_eq_tiltedCaps hθ hθ'] at hf ⊢
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  apply exists_primitive_convex_union (p := 0)
    (isOpen_tiltedCap R (Real.sin θ) (Real.cos θ))
    (isOpen_tiltedCap R (Real.sin θ) (-Real.cos θ))
    (convex_tiltedCap R (Real.sin θ) (Real.cos θ))
    (convex_tiltedCap R (Real.sin θ) (-Real.cos θ)) _ _ hf
  all_goals simp only [tiltedCap, mem_setOf_eq, norm_zero, zero_re, zero_im,
    mul_zero, add_zero]; exact ⟨by linarith, hs⟩

end CriticalFK.F02
