import CriticalFK.F06StraightEdge

/-! # Coordinate descriptions of horizontal and vertical segments -/

namespace CriticalFK.F06

open Set

theorem mem_horizontal_segment {p : ℂ} {x₁ x₂ y : ℝ} (hx : x₁ < x₂) :
    p ∈ segment ℝ (⟨x₁, y⟩ : ℂ) ⟨x₂, y⟩ ↔ p.im = y ∧ x₁ ≤ p.re ∧ p.re ≤ x₂ := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.sub_re, Complex.sub_im, smul_eq_mul, sub_self, mul_zero, add_zero]
    exact ⟨trivial, by nlinarith, by nlinarith⟩
  · rintro ⟨him, h1, h2⟩
    refine ⟨(p.re - x₁) / (x₂ - x₁),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      field_simp [sub_ne_zero.mpr hx.ne']
      ring
    · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul,
        sub_self, mul_zero, add_zero]
      exact him.symm

theorem mem_vertical_segment {p : ℂ} {x y₁ y₂ : ℝ} (hy : y₁ < y₂) :
    p ∈ segment ℝ (⟨x, y₁⟩ : ℂ) ⟨x, y₂⟩ ↔ p.re = x ∧ y₁ ≤ p.im ∧ p.im ≤ y₂ := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.sub_re, Complex.sub_im, smul_eq_mul, sub_self, mul_zero, add_zero]
    exact ⟨trivial, by nlinarith, by nlinarith⟩
  · rintro ⟨hre, h1, h2⟩
    refine ⟨(p.im - y₁) / (y₂ - y₁),
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul,
        sub_self, mul_zero, add_zero]
      exact hre.symm
    · simp only [Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]
      field_simp [sub_ne_zero.mpr hy.ne']
      ring

end CriticalFK.F06
