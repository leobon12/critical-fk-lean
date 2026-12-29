import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.HasPrimitives
import QuantumZipper.Proofs.Complex.KoebeCovering

/-! P25, univalent self-maps of the disc, pointwise part: the hyperbolic derivative at a point
against Poisson integrals of `1 - |ψ|^(2N)`. -/
noncomputable section
open Set Filter Topology Metric Complex Real
namespace CriticalFK.P25.Disc

/-- The pseudo-hyperbolic quotient. -/
def quo (a b : ℂ) : ℂ := (b - a) / (1 - (starRingEnd ℂ) a * b)

theorem den_ne {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : 1 - (starRingEnd ℂ) a * b ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) a * b = 1 := by linear_combination -h
  have h2 : ‖a‖ * ‖b‖ = 1 := by
    have := congrArg norm h1
    simpa using this
  nlinarith [norm_nonneg a, norm_nonneg b]

theorem den_ge {a b : ℂ} (hb : ‖b‖ ≤ 1) :
    1 - ‖a‖ ≤ ‖1 - (starRingEnd ℂ) a * b‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) a * b)
  have h2 : ‖(starRingEnd ℂ) a * b‖ ≤ ‖a‖ := by
    simp only [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg a, norm_nonneg b]
  simp only [norm_one] at h
  linarith

theorem one_sub_sq {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    1 - ‖quo a b‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * b‖ ^ 2 := by
  have h0 := den_ne ha hb
  have h1 : ‖1 - (starRingEnd ℂ) a * b‖ ^ 2 ≠ 0 := by positivity
  rw [quo, norm_div, div_pow, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

theorem one_sub_sq_le {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    1 - ‖quo a b‖ ^ 2 ≤ 4 * (1 - ‖b‖ ^ 2) / (1 - ‖a‖ ^ 2) := by
  have hd := den_ge (a := a) hb
  have ha0 := norm_nonneg a
  have hb0 := norm_nonneg b
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
  have h2 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith
  have h3 : (1 - ‖a‖ ^ 2) / 2 ≤ ‖1 - (starRingEnd ℂ) a * b‖ := by nlinarith
  have h4 : ((1 - ‖a‖ ^ 2) / 2) ^ 2 ≤ ‖1 - (starRingEnd ℂ) a * b‖ ^ 2 := by
    gcongr
  rw [one_sub_sq ha hb]
  calc _ ≤ (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ((1 - ‖a‖ ^ 2) / 2) ^ 2 := by
        gcongr
    _ = _ := by field_simp; ring

theorem quo_norm_lt {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖quo a b‖ < 1 := by
  have h := one_sub_sq ha hb.le
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h0 := den_ne ha hb.le
  have h3 : 0 < 1 - ‖quo a b‖ ^ 2 := by rw [h]; positivity
  nlinarith [norm_nonneg (quo a b)]

/-- The Green function of the disc is at most linear in the second boundary distance. -/
theorem neg_log_le {κ t : ℝ} (hκ : 0 < κ) (h : κ ≤ t) :
    -Real.log t ≤ (1 - t ^ 2) / (2 * κ ^ 2) ∨ 1 ≤ t := by
  by_cases h1 : 1 ≤ t
  · exact Or.inr h1
  left
  have ht : 0 < t := hκ.trans_le h
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (t ^ 2)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_pow] at h2
  push_cast at h2
  have h3 : (t ^ 2)⁻¹ - 1 = (1 - t ^ 2) / t ^ 2 := by field_simp
  have h4 : (1 - t ^ 2) / t ^ 2 ≤ (1 - t ^ 2) / κ ^ 2 := by
    apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
    gcongr
  have h5 : (1 - t ^ 2) / (2 * κ ^ 2) = ((1 - t ^ 2) / κ ^ 2) / 2 := by field_simp
  rw [h5]; linarith

/-- The minimum of `1` and a linear bound against a power. -/
theorem cut_le {A ρ s : ℝ} {N : ℕ} (hN : N ≠ 0) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hs : 0 < s)
    (hs1 : s < 1) (hA : 0 ≤ A) {u : ℝ} (h1 : u ≤ 1) (h2 : u ≤ A * (1 - ρ)) :
    u ≤ A * s + (1 - (1 - s) ^ N)⁻¹ * (1 - ρ ^ N) := by
  have h3 : (1 - s) ^ N < 1 := pow_lt_one₀ (by linarith) (by linarith) hN
  have h4 : 0 ≤ 1 - ρ ^ N := by have := pow_le_one₀ (n := N) hρ0 hρ; linarith
  have h5 : 0 < 1 - (1 - s) ^ N := by linarith
  by_cases h : 1 - s ≤ ρ
  · have : 0 ≤ (1 - (1 - s) ^ N)⁻¹ * (1 - ρ ^ N) := by positivity
    nlinarith
  · push Not at h
    have h6 : ρ ^ N ≤ (1 - s) ^ N := by gcongr
    have h7 : 1 ≤ (1 - (1 - s) ^ N)⁻¹ * (1 - ρ ^ N) := by
      rw [inv_mul_eq_div, le_div_iff₀ h5]; linarith
    nlinarith

end CriticalFK.P25.Disc
