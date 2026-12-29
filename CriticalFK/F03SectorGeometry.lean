import CriticalFK.F03ComplexRoot
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def sectorConstant (ε : ℝ) : ℝ := Real.sqrt ((1 - cos ε) / 2)

lemma sectorConstant_pos {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π) : 0 < sectorConstant ε := by
  have hc : cos ε < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hεπ.le hε
  unfold sectorConstant
  exact sqrt_pos.mpr (by linarith)

lemma sector_re_lower {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hz : z ∈ slitSector ε) :
    -(cos ε) * ‖z‖ ≤ z.re := by
  have hcos : -(cos ε) ≤ cos z.arg := by
    have h := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
      (show π - ε ≤ π by linarith) hz.2.le
    simpa only [cos_abs, cos_pi_sub] using h
  rw [← Complex.norm_mul_cos_arg z]
  nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hcos)]

lemma norm_add_ofReal_sq (z : ℂ) (x : ℝ) :
    ‖z + (x : ℂ)‖ ^ 2 = ‖z‖ ^ 2 + 2 * x * z.re + x ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
  ring

/-- Positive real shifts stay uniformly separated from cancellation in a slit sector. -/
theorem sector_norm_add_lower {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {z : ℂ} (hz : z ∈ slitSector ε) {x : ℝ} (hx : 0 ≤ x) :
    sectorConstant ε * (‖z‖ + x) ≤ ‖z + (x : ℂ)‖ := by
  have hc : cos ε ≤ 1 := cos_le_one ε
  have hc' : -1 ≤ cos ε := neg_one_le_cos ε
  have hre := sector_re_lower hε hz
  have hsq : ((1 - cos ε) / 2) * (‖z‖ + x) ^ 2 ≤ ‖z + (x : ℂ)‖ ^ 2 := by
    rw [norm_add_ofReal_sq]
    have hp := mul_nonneg (show 0 ≤ (1 + cos ε) / 2 by linarith) (sq_nonneg (‖z‖ - x))
    have hq := mul_nonneg (show 0 ≤ 2 * x by positivity)
      (show 0 ≤ z.re + cos ε * ‖z‖ by linarith)
    nlinarith [hp, hq]
  have hk : 0 ≤ (1 - cos ε) / 2 := by linarith
  have he : (sectorConstant ε * (‖z‖ + x)) ^ 2 =
      ((1 - cos ε) / 2) * (‖z‖ + x) ^ 2 := by
    rw [mul_pow, sectorConstant, sq_sqrt hk]
  apply (sq_le_sq₀ (mul_nonneg (sectorConstant_pos hε hεπ).le
    (add_nonneg (norm_nonneg _) hx)) (norm_nonneg _)).mp
  rwa [he]

lemma sectorConstant_le_one (ε : ℝ) : sectorConstant ε ≤ 1 := by
  apply Real.sqrt_le_one.mpr
  linarith [neg_one_le_cos ε]

lemma slitSector_subset_slitPlane {ε : ℝ} (hε : 0 < ε) : slitSector ε ⊆ Complex.slitPlane := by
  intro z hz
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, hz.1⟩
  intro he
  have h := hz.2
  rw [he, abs_of_pos pi_pos] at h
  linarith

lemma sector_norm_affine_lower {ε : ℝ} (hε : 0 < ε) (hεπ : ε < π)
    {z : ℂ} (hz : z ∈ slitSector ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sectorConstant ε * (a * ‖z‖ + b) ≤ ‖(a : ℂ) * z + (b : ℂ)‖ := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [← h]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb]
    exact mul_le_of_le_one_left hb (sectorConstant_le_one ε)
  · have hlow := sector_norm_add_lower hε hεπ hz (div_nonneg hb h.le)
    have he : (a : ℂ) * z + (b : ℂ) = (a : ℂ) * (z + ((b / a : ℝ) : ℂ)) := by
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
      push_cast
      field_simp [haC] <;> ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    calc
      _ = a * (sectorConstant ε * (‖z‖ + b / a)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow h.le

end CriticalFK.F03
