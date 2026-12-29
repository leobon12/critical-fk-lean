import CriticalFK.F01ConeAngles
import Mathlib.Algebra.Order.Floor.Semiring

/-! The power sectors cover a whole disk, with the expected radial coordinate. -/

noncomputable section
open Set Complex Metric

namespace CriticalFK.F01

theorem exists_nonpositive_argument (z : ℂ) :
    ∃ θ : ℝ, -(2 * Real.pi) ≤ θ ∧ θ ≤ 0 ∧
      z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  by_cases h : z.arg ≤ 0
  · exact ⟨z.arg, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], h,
      (Complex.norm_mul_exp_arg_mul_I z).symm⟩
  · refine ⟨z.arg - 2 * Real.pi, by linarith, ?_, ?_⟩
    · linarith [Complex.arg_le_pi z, Real.pi_pos]
    · push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem polar_wedge {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Icc 0 (Real.pi / 3)) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ wedge60 := by
  apply wedge_of_arg_bounds
  have ha : (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).arg = θ := by
    rw [Complex.exp_mul_I]
    have hθ' : θ ∈ Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
    exact Complex.arg_mul_cos_add_sin_mul_I hr hθ'
  simpa only [ha, mem_Icc] using hθ

theorem conePower_polar (d k : ℕ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc 0 (Real.pi / 3)) :
    conePower d k ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (r ^ coneExponent d : ℝ) *
        Complex.exp (((θ * coneExponent d - (k : ℝ) * (2 * Real.pi / d) : ℝ) : ℂ) *
          Complex.I) := by
  have hn : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  have hlog : Complex.log (Complex.exp ((θ : ℂ) * Complex.I)) = (θ : ℂ) * Complex.I := by
    apply Complex.log_exp <;> simp only [Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    · linarith [Real.pi_pos, hθ.1]
    · linarith [Real.pi_pos, hθ.2]
  rw [conePower_exp hn, Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), hlog,
    Real.rpow_def_of_pos hr, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Choose the sector by rounding a nonpositive angular coordinate upward. -/
theorem cone_angular_cover {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ : θ ∈ Icc (-(2 * Real.pi)) 0) :
    ∃ (k : ℕ) (φ : ℝ), φ ∈ Icc 0 (Real.pi / 3) ∧
      φ * coneExponent d - (k : ℝ) * (2 * Real.pi / d) = θ := by
  let u : ℝ := -(d : ℝ) * θ / (2 * Real.pi)
  have hu : 0 ≤ u := div_nonneg
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg d)) hθ.2)
    (by positivity)
  let k : ℕ := ⌈u⌉₊
  have hlu : u ≤ (k : ℝ) := Nat.le_ceil u
  have hku : (k : ℝ) < u + 1 := Nat.ceil_lt_add_one hu
  refine ⟨k, Real.pi / 3 * ((k : ℝ) - u), ⟨?_, ?_⟩, ?_⟩
  · positivity
  · nlinarith [Real.pi_pos]
  · have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    dsimp [u, coneExponent]
    field_simp
    ring

theorem exists_conePower_preimage {d : ℕ} (hd : 0 < d) (ζ : ℂ) :
    ∃ (k : Fin d) (z : ℂ), z ∈ wedge60 ∧ conePower d k.val z = ζ := by
  by_cases hζ : ζ = 0
  · refine ⟨⟨0, hd⟩, 0, by simp [wedge60], ?_⟩
    rw [conePower_zero hd, hζ]
  obtain ⟨θ, hθlo, hθhi, hζpolar⟩ := exists_nonpositive_argument ζ
  obtain ⟨k, φ, hφ, hangle⟩ := cone_angular_cover hd ⟨hθlo, hθhi⟩
  let r : ℝ := ‖ζ‖ ^ (coneExponent d)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr hζ) _
  have hrpow : r ^ coneExponent d = ‖ζ‖ := by
    dsimp [r]
    rw [← Real.rpow_mul (norm_nonneg ζ), inv_mul_cancel₀ (coneExponent_pos hd).ne',
      Real.rpow_one]
  refine ⟨⟨k % d, Nat.mod_lt k hd⟩,
    (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I), polar_wedge hr hφ, ?_⟩
  rw [conePower_mod hd, conePower_polar d k hr hφ, hangle, hrpow]
  exact hζpolar.symm

theorem exists_conePower_preimage_disk {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (ζ : ℂ) (hζ : ‖ζ‖ ≤ ρ ^ coneExponent d) :
    ∃ (k : Fin d) (z : WedgeDisk ρ), conePower d k.val z.val = ζ := by
  obtain ⟨k, z, hz, he⟩ := exists_conePower_preimage hd ζ
  have hn : ‖z‖ ≤ ρ := by
    apply (Real.rpow_le_rpow_iff (norm_nonneg z) hρ (coneExponent_pos hd)).mp
    rw [← norm_conePower d k.val z, he]
    exact hζ
  exact ⟨k, ⟨z, hz, mem_closedBall_zero_iff.mpr hn⟩, he⟩

theorem conePower_mem_disk {d : ℕ} (hd : 0 < d) (k : ℕ) {ρ : ℝ}
    (z : WedgeDisk ρ) : conePower d k z.val ∈ closedBall 0 (ρ ^ coneExponent d) := by
  rw [mem_closedBall_zero_iff, norm_conePower]
  exact Real.rpow_le_rpow (norm_nonneg z.val)
    (mem_closedBall_zero_iff.mp z.property.2) (coneExponent_pos hd).le

end CriticalFK.F01
