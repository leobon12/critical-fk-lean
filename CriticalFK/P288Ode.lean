import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! P288, 2: the flow of `u = Z - X` near a gap `X` which closes. `u' = -2u/(X(X+u))`, so `u e^{2A}`, `A = ∫ 1/X²`, is almost constant as long as `|u|/X` is
small and integrable against `dA`. If `X` does not fall faster than `e^{-3A/2}`, the flow is affine near `X` up to a small relative error. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate

namespace CriticalFK.P288.Ode

/-- A solution near the gap `X` on `[t,s]`; all functions are continued by constants. -/
structure Sol (X : ℝ → ℝ) (t s : ℝ) (v : ℝ → ℂ) : Prop where
  cont : Continuous v
  ne : ∀ r, (X r : ℂ) + v r ≠ 0
  der : ∀ r ∈ Ico t s, HasDerivWithinAt v (-2 * v r / (X r * (X r + v r))) (Ici r) r

variable {X : ℝ → ℝ} {t s : ℝ} {u v : ℝ → ℂ}

/-- The clock. -/
def clk (X : ℝ → ℝ) (t r : ℝ) : ℝ := ∫ a in t..r, 1 / X a ^ 2

section
variable (hX : Continuous X) (hp : ∀ r, 0 < X r)
include hX hp

theorem cont_inv : Continuous fun a => 1 / X a ^ 2 := continuous_const.div (hX.pow 2) fun a => (pow_pos (hp a) 2).ne'

theorem der_clk (r : ℝ) : HasDerivAt (clk X t) (1 / X r ^ 2) r :=
  intervalIntegral.integral_hasDerivAt_right ((cont_inv hX hp).intervalIntegrable _ _) ((cont_inv hX hp).stronglyMeasurableAtFilter _ _)
    (cont_inv hX hp).continuousAt

theorem cont_clk : Continuous (clk X t) := continuous_iff_continuousAt.2 fun r => (der_clk hX hp r).continuousAt

theorem clk_mono : Monotone (clk X t) :=
  monotone_of_deriv_nonneg (fun r => (der_clk hX hp r).differentiableAt) fun r => by
    rw [(der_clk hX hp r).deriv]; have := hp r; positivity

omit hX hp in
theorem clk_self : clk X t t = 0 := intervalIntegral.integral_same

theorem clk_nonneg {r : ℝ} (hr : t ≤ r) : 0 ≤ clk X t r := clk_self (X := X) (t := t) ▸ clk_mono hX hp hr

/-- **The small solution** stays small. -/
theorem small (hu : Sol X t s u) {θ K : ℝ} (hK : 0 < K) (hE : ∀ r ∈ Icc t s, X t ≤ K * X r * Real.exp (3 / 2 * clk X t r))
    (h0 : ‖u t‖ ≤ θ * X t) (hθ : 0 ≤ θ) (hs : θ * K ≤ 1 / 8) :
    ∀ r ∈ Icc t s, ‖u r‖ ≤ θ * K * Real.exp (-(clk X t r) / 4) * X r := by
  have hA := cont_clk (t := t) hX hp
  -- decay as long as `|u| ≤ X/7`
  have step : ∀ r₁ ∈ Icc t s, (∀ r ∈ Ico t r₁, ‖u r‖ ≤ X r / 7) → ‖u r₁‖ ≤ θ * K * Real.exp (-(clk X t r₁) / 4) * X r₁ := by
    intro r₁ hr₁ hsm
    let G : ℝ → ℝ := fun r => ‖u r‖ ^ 2 * Real.exp (7 / 2 * clk X t r)
    have hG : G r₁ ≤ G t := by
      refine image_le_of_deriv_right_le_deriv_boundary (f := G) (B := fun _ => G t) (B' := fun _ => 0) (a := t) (b := r₁)
        (f' := fun r => 2 * inner ℝ (u r) (-2 * u r / (X r * (X r + u r))) * Real.exp (7 / 2 * clk X t r) +
          ‖u r‖ ^ 2 * (Real.exp (7 / 2 * clk X t r) * (7 / 2 * (1 / X r ^ 2))))
        ((((hu.cont.norm).pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hA))).continuousOn) ?_ le_rfl continuousOn_const
        (fun _ _ => hasDerivWithinAt_const _ _ _) ?_ ⟨hr₁.1, le_rfl⟩
      · intro r hr
        have d1 := (hu.der r ⟨hr.1, hr.2.trans_le hr₁.2⟩).norm_sq
        have d2 := ((((der_clk (t := t) hX hp r).const_mul (7 / 2)).exp).hasDerivWithinAt (s := Ici r))
        exact d1.mul d2
      · intro r hr
        have hXr := hp r
        have h7 := hsm r hr
        set z := u r with hz
        have hne := hu.ne r
        have hn2 : 0 < normSq ((X r : ℂ) + z) := normSq_pos.2 hne
        have e1 : inner ℝ z (-2 * z / (X r * (X r + z))) = -2 * ‖z‖ ^ 2 * ((X r + z.re) / (X r * normSq ((X r : ℂ) + z))) := by
          rw [Complex.inner, show -2 * z / (X r * (X r + z)) * conj z = ((-2 * normSq z / X r : ℝ) : ℂ) * ((X r : ℂ) + z)⁻¹ by
            rw [show -2 * z / (X r * (X r + z)) * conj z = -2 * (z * conj z) / X r * ((X r : ℂ) + z)⁻¹ by
              rw [div_mul_eq_div_div, div_eq_mul_inv _ ((X r : ℂ) + z)]; ring, mul_conj]
            push_cast; ring, re_ofReal_mul, inv_re, normSq_eq_norm_sq z]
          simp only [add_re, ofReal_re]
          field_simp
        have h8 : 7 / 8 * (1 / X r ^ 2) ≤ (X r + z.re) / (X r * normSq ((X r : ℂ) + z)) := by
          have hre := abs_le.1 (abs_re_le_norm z)
          have e2 : normSq ((X r : ℂ) + z) = X r ^ 2 + 2 * X r * z.re + ‖z‖ ^ 2 := by
            rw [← normSq_eq_norm_sq, normSq_apply, normSq_apply]; simp; ring
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), e2]
          have h9 : ‖z‖ ^ 2 ≤ X r / 7 * ‖z‖ := by nlinarith [norm_nonneg z]
          have h10 : 7 / 8 * (X r ^ 2 + 2 * X r * z.re + ‖z‖ ^ 2) ≤ X r * (X r + z.re) := by nlinarith [norm_nonneg z]
          calc 7 / 8 * (X r * (X r ^ 2 + 2 * X r * z.re + ‖z‖ ^ 2)) = X r * (7 / 8 * (X r ^ 2 + 2 * X r * z.re + ‖z‖ ^ 2)) := by ring
            _ ≤ X r * (X r * (X r + z.re)) := mul_le_mul_of_nonneg_left h10 hXr.le
            _ = _ := by ring
        rw [e1]
        have hex := Real.exp_pos (7 / 2 * clk X t r)
        have h11 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ‖z‖)
        have : (2 * (-2 * ‖z‖ ^ 2 * ((X r + z.re) / (X r * normSq ((X r : ℂ) + z)))) + ‖z‖ ^ 2 * (7 / 2 * (1 / X r ^ 2))) ≤ 0 := by
          nlinarith
        calc _ = (2 * (-2 * ‖z‖ ^ 2 * ((X r + z.re) / (X r * normSq ((X r : ℂ) + z)))) + ‖z‖ ^ 2 * (7 / 2 * (1 / X r ^ 2))) *
              Real.exp (7 / 2 * clk X t r) := by ring
          _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hex.le
    have h1 : ‖u r₁‖ ^ 2 * Real.exp (7 / 2 * clk X t r₁) ≤ ‖u t‖ ^ 2 := by
      have : G t = ‖u t‖ ^ 2 := by show ‖u t‖ ^ 2 * Real.exp (7 / 2 * clk X t t) = _; rw [clk_self]; simp
      exact this ▸ hG
    have h2 : ‖u r₁‖ * Real.exp (7 / 4 * clk X t r₁) ≤ ‖u t‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have e4 : Real.exp (7 / 4 * clk X t r₁) ^ 2 = Real.exp (7 / 2 * clk X t r₁) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [mul_pow, e4]; exact h1
    have h3 := hE r₁ hr₁
    have h4 : ‖u r₁‖ * Real.exp (7 / 4 * clk X t r₁) ≤ θ * (K * X r₁ * Real.exp (3 / 2 * clk X t r₁)) :=
      h2.trans (h0.trans (mul_le_mul_of_nonneg_left h3 hθ))
    have e3 : Real.exp (3 / 2 * clk X t r₁) = Real.exp (-(clk X t r₁) / 4) * Real.exp (7 / 4 * clk X t r₁) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e3] at h4
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (7 / 4 * clk X t r₁))
    calc _ ≤ _ := h4
      _ = _ := by ring
  have hgood : ∀ r ∈ Icc t s, ‖u r‖ < X r / 7 := by
    by_contra hc
    push Not at hc
    let A := {r ∈ Icc t s | X r / 7 ≤ ‖u r‖}
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le (hX.div_const 7) hu.cont.norm)
    obtain ⟨r₁, hr₁, hmin⟩ := hAc.exists_isMinOn (by obtain ⟨r, h1, h2⟩ := hc; exact ⟨r, h1, h2⟩) continuous_id.continuousOn
    have h5 := step r₁ hr₁.1 fun r hr => by
      by_contra hn
      exact absurd (hmin (show r ∈ A from ⟨⟨hr.1, hr.2.le.trans hr₁.1.2⟩, (not_le.1 hn).le⟩)) (not_le.2 hr.2)
    have h6 : Real.exp (-(clk X t r₁) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by have := clk_nonneg hX hp hr₁.1.1; linarith)
    have hXr := hp r₁
    have h7 : θ * K * Real.exp (-(clk X t r₁) / 4) ≤ 1 / 8 :=
      (mul_le_mul hs h6 (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
    have h8 := mul_le_mul_of_nonneg_right h7 hXr.le
    have h9 : X r₁ / 7 ≤ ‖u r₁‖ := hr₁.2
    linarith
  exact fun r hr => step r hr fun a ha => (hgood a ⟨ha.1, ha.2.le.trans hr.2⟩).le

/-- **Almost constant**: between `a` and `s` the function `v e^{2A}` changes by a factor near 1. -/
theorem factor (hv : Sol X t s v) {ζ a : ℝ} (hζ : 0 ≤ ζ) (h8 : ζ ≤ 1 / 8) (ha : a ∈ Icc t s)
    (hsm : ∀ r ∈ Icc a s, ‖v r‖ ≤ ζ * Real.exp (-(clk X t r) / 4) * X r) :
    ∃ x : ℂ, ‖x‖ ≤ 12 * ζ ∧ v s * Real.exp (2 * clk X t s) = v a * Real.exp (2 * clk X t a) * cexp x := by
  have hA := cont_clk (t := t) hX hp
  have hXne : ∀ r, (X r : ℂ) ≠ 0 := fun r => ofReal_ne_zero.2 (hp r).ne'
  let h : ℝ → ℂ := fun r => 2 * v r / (X r ^ 2 * (X r + v r))
  have hXc : Continuous fun r => (X r : ℂ) := continuous_ofReal.comp hX
  have hh : Continuous h := (continuous_const.mul hv.cont).div ((hXc.pow 2).mul (hXc.add hv.cont)) fun r =>
    mul_ne_zero (pow_ne_zero 2 (hXne r)) (hv.ne r)
  have dH : ∀ r, HasDerivAt (fun r => ∫ b in a..r, h b) (h r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _) (hh.stronglyMeasurableAtFilter _ _) hh.continuousAt
  let g : ℝ → ℂ := fun r => v r * Real.exp (2 * clk X t r) * cexp (-∫ b in a..r, h b)
  have hEc : Continuous fun r => ((Real.exp (2 * clk X t r) : ℝ) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hA))
  have hHc : Continuous fun r => ∫ b in a..r, h b := continuous_iff_continuousAt.2 fun r => (dH r).continuousAt
  have hg : ∀ r ∈ Icc a s, g r = g a := by
    refine constant_of_has_deriv_right_zero ((hv.cont.mul hEc).mul (continuous_exp.comp hHc.neg)).continuousOn fun r hr => ?_
    have d1 := hv.der r ⟨ha.1.trans hr.1, hr.2⟩
    have d2 : HasDerivWithinAt (fun r => ((Real.exp (2 * clk X t r) : ℝ) : ℂ)) ((Real.exp (2 * clk X t r) * (2 * (1 / X r ^ 2)) : ℝ) : ℂ) (Ici r) r :=
      (((der_clk (t := t) hX hp r).const_mul 2).exp.ofReal_comp).hasDerivWithinAt
    have d3 := ((dH r).neg.cexp).hasDerivWithinAt (s := Ici r)
    have d4 := (d1.mul d2).mul d3
    refine d4.congr_deriv ?_
    have n1 := hXne r
    have n2 := hv.ne r
    simp only [Pi.mul_apply, Pi.neg_apply]
    generalize cexp (-∫ b in a..r, h b) = E₁
    push_cast
    generalize cexp (2 * (clk X t r : ℂ)) = E₂
    simp only [h]
    field_simp
    ring
  refine ⟨∫ b in a..s, h b, ?_, ?_⟩
  · have hle : ∀ r ∈ Icc a s, ‖h r‖ ≤ 3 * ζ * Real.exp (-(clk X t r) / 4) / X r ^ 2 := by
      intro r hr
      have hXr := hp r
      have h1 := hsm r hr
      have h2 : Real.exp (-(clk X t r) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by have := clk_nonneg hX hp (ha.1.trans hr.1); linarith)
      have h3 : ‖v r‖ ≤ X r / 8 := by
        refine h1.trans ?_
        have := mul_le_mul h8 h2 (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1 / 8)
        nlinarith
      have h4 : 7 / 8 * X r ≤ ‖(X r : ℂ) + v r‖ := by
        have := norm_sub_le ((X r : ℂ) + v r) (v r)
        rw [add_sub_cancel_right, norm_real, Real.norm_of_nonneg hXr.le] at this
        linarith
      show ‖2 * v r / (X r ^ 2 * (X r + v r))‖ ≤ _
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hXr.le, norm_ofNat]
      rw [div_le_div_iff₀ (by have := norm_pos_iff.2 (hv.ne r); positivity) (by positivity)]
      have h5 : 2 * ‖v r‖ ≤ 3 * ζ * Real.exp (-(clk X t r) / 4) * ‖(X r : ℂ) + v r‖ := by
        have h6 : 0 ≤ ζ * Real.exp (-(clk X t r) / 4) := mul_nonneg hζ (Real.exp_pos _).le
        nlinarith [mul_le_mul_of_nonneg_left h4 h6]
      calc 2 * ‖v r‖ * X r ^ 2 ≤ 3 * ζ * Real.exp (-(clk X t r) / 4) * ‖(X r : ℂ) + v r‖ * X r ^ 2 := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by ring
    have hc1 : Continuous fun r => 3 * ζ * Real.exp (-(clk X t r) / 4) / X r ^ 2 :=
      (continuous_const.mul (Real.continuous_exp.comp ((hA.neg).div_const 4))).div (hX.pow 2) fun r => (pow_pos (hp r) 2).ne'
    have h1 := intervalIntegral.norm_integral_le_of_norm_le ha.2 (Eventually.of_forall fun r hr => hle r ⟨hr.1.le, hr.2⟩)
      (hc1.intervalIntegrable (μ := volume) a s)
    have h2 : ∫ r in a..s, 3 * ζ * Real.exp (-(clk X t r) / 4) / X r ^ 2 =
        -12 * ζ * Real.exp (-(clk X t s) / 4) - -12 * ζ * Real.exp (-(clk X t a) / 4) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -12 * ζ * Real.exp (-(clk X t r) / 4)) (fun r _ => ?_)
        (hc1.intervalIntegrable _ _)
      have := (((der_clk (t := t) hX hp r).neg.div_const 4).exp.const_mul (-12 * ζ))
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    rw [h2] at h1
    have h3 : Real.exp (-(clk X t a) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by have := clk_nonneg hX hp ha.1; linarith)
    have h4 := (Real.exp_pos (-(clk X t s) / 4)).le
    nlinarith [mul_nonneg hζ h4, mul_le_mul_of_nonneg_left h3 hζ]
  · have h1 := hg s ⟨ha.2, le_rfl⟩
    simp only [g, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at h1
    rw [← h1, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end

end CriticalFK.P288.Ode
