import CriticalFK.P288Ode
import Mathlib.Analysis.Complex.ExponentialBounds

/-! P288, 3: near a closing gap the flow is affine up to a small relative error, for all later times at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Complex

namespace CriticalFK.P288.Ode

variable {X : ℝ → ℝ} {t s : ℝ} {u v : ℝ → ℂ}

/-- **The flow is almost affine**: the position of `v` relative to the size of `u` is almost the same at the times `t` and `s`. -/
theorem affine (hX : Continuous X) (hp : ∀ r, 0 < X r) (hu : Sol X t s u) (hv : Sol X t s v) (hts : t ≤ s) {θ K M : ℝ} (hK : 0 < K)
    (hE : ∀ r ∈ Icc t s, X t ≤ K * X r * Real.exp (3 / 2 * clk X t r)) (h0 : ‖u t‖ ≤ θ * X t) (hut : u t ≠ 0) (hM : 1 ≤ M)
    (hs : 72 * M * θ * K ≤ 1) (hvs : ‖v s‖ ≤ M * ‖u s‖) :
    ‖v t / ‖u t‖ - v s / ‖u s‖‖ ≤ 72 * M ^ 2 * θ * K := by
  have hθ : 0 ≤ θ := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (hp t)
    linarith [norm_nonneg (u t)]
  have hθK : 0 ≤ θ * K := mul_nonneg hθ hK.le
  have hMK : θ * K ≤ M * (θ * K) := le_mul_of_one_le_left hθK hM
  have h72 : 72 * (M * (θ * K)) ≤ 1 := by linarith [show 72 * M * θ * K = 72 * (M * (θ * K)) by ring]
  have hsu := small hX hp hu hK hE h0 hθ (by linarith)
  have fu : ∀ a ∈ Icc t s, ∃ x : ℂ, ‖x‖ ≤ 12 * (θ * K) ∧ u s * Real.exp (2 * clk X t s) = u a * Real.exp (2 * clk X t a) * cexp x :=
    fun a ha => factor hX hp hu hθK (by linarith) ha fun r hr => hsu r ⟨ha.1.trans hr.1, hr.2⟩
  have hexp : ∀ r : ℝ, ((Real.exp r : ℝ) : ℂ) ≠ 0 := fun r => ofReal_ne_zero.2 (Real.exp_pos r).ne'
  have hus : u s ≠ 0 := by
    obtain ⟨x, -, hx⟩ := fu t ⟨le_rfl, hts⟩
    intro h
    rw [h, zero_mul] at hx
    exact mul_ne_zero (mul_ne_zero hut (hexp _)) (Complex.exp_ne_zero x) hx.symm
  have hua : ∀ a ∈ Icc t s, u a ≠ 0 := fun a ha h => by
    obtain ⟨x, -, hx⟩ := fu a ha
    rw [h, zero_mul, zero_mul] at hx
    exact mul_ne_zero hus (hexp _) hx
  -- the relation between two times, for `v` controlled by `u`
  have key : ∀ a ∈ Icc t s, (∀ r ∈ Icc a s, ‖v r‖ ≤ 2 * M * ‖u r‖) →
      ∃ z : ℂ, ‖z‖ ≤ 36 * (M * (θ * K)) ∧ v a / ‖u a‖ = v s / ‖u s‖ * cexp z := by
    intro a ha hr
    obtain ⟨y, hy, ey⟩ := fu a ha
    obtain ⟨x, hx, ex⟩ := factor hX hp hv (ζ := 2 * M * (θ * K)) (by positivity) (by linarith) ha fun r hr' => by
      refine (hr r hr').trans ?_
      have := mul_le_mul_of_nonneg_left (hsu r ⟨ha.1.trans hr'.1, hr'.2⟩) (by positivity : 0 ≤ 2 * M)
      linarith
    refine ⟨-x + (y.re : ℂ), ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_real]
      have := abs_re_le_norm y
      rw [← Real.norm_eq_abs] at this
      linarith
    · have nu : ‖u s‖ * Real.exp (2 * clk X t s) = ‖u a‖ * Real.exp (2 * clk X t a) * Real.exp y.re := by
        have := congrArg norm ey
        simpa only [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp] using this
      have n1 : ((‖u a‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hua a ha))
      have n2 : ((‖u s‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hus)
      have nu' : ((‖u s‖ : ℝ) : ℂ) * (Real.exp (2 * clk X t s) : ℝ) = (‖u a‖ : ℝ) * (Real.exp (2 * clk X t a) : ℝ) * (Real.exp y.re : ℝ) := by
        exact_mod_cast nu
      rw [Complex.exp_add, Complex.exp_neg, ← ofReal_exp, div_eq_iff n1]
      have e1 : v s = v a * (Real.exp (2 * clk X t a) : ℝ) * cexp x / (Real.exp (2 * clk X t s) : ℝ) := by rw [eq_div_iff (hexp _), ex]
      have e2 : ((‖u s‖ : ℝ) : ℂ) = (‖u a‖ : ℝ) * (Real.exp (2 * clk X t a) : ℝ) * (Real.exp y.re : ℝ) / (Real.exp (2 * clk X t s) : ℝ) := by
        rw [eq_div_iff (hexp _), nu']
      rw [e1, e2]
      have h1 := hexp (2 * clk X t a)
      have h2 := hexp (2 * clk X t s)
      have h3 := hexp y.re
      have h4 := Complex.exp_ne_zero x
      field_simp
  have pos : ∀ a ∈ Icc t s, 0 < ‖u a‖ := fun a ha => norm_pos_iff.2 (hua a ha)
  have ratio : ∀ a ∈ Icc t s, ∀ z : ℂ, ‖z‖ ≤ 36 * (M * (θ * K)) → v a / ‖u a‖ = v s / ‖u s‖ * cexp z → ‖v a‖ < 2 * M * ‖u a‖ := by
    intro a ha z hz e
    have h1 := congrArg norm e
    rw [norm_div, norm_mul, norm_div, norm_real, norm_real, norm_norm, norm_norm] at h1
    have h2 : ‖v s‖ / ‖u s‖ ≤ M := (div_le_iff₀ (pos s ⟨hts, le_rfl⟩)).2 hvs
    have h3 : ‖cexp z‖ < 2 := by
      refine (norm_exp_le_exp_norm z).trans_lt ?_
      calc Real.exp ‖z‖ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
        _ < 2 := by
          have h5 := Real.exp_one_lt_d9
          have h6 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have h7 := Real.exp_pos (1 / 2)
          nlinarith
    have h4 : ‖v a‖ / ‖u a‖ < 2 * M := by
      rw [h1]
      calc _ ≤ M * ‖cexp z‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ < M * 2 := mul_lt_mul_of_pos_left h3 (by linarith)
        _ = _ := by ring
    exact (div_lt_iff₀ (pos a ha)).1 h4
  have all : ∀ a ∈ Icc t s, ‖v a‖ < 2 * M * ‖u a‖ := by
    by_contra hc
    push Not at hc
    let A := {r ∈ Icc t s | 2 * M * ‖u r‖ ≤ ‖v r‖}
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le (continuous_const.mul hu.cont.norm) hv.cont.norm)
    obtain ⟨a, ha, hmax⟩ := hAc.exists_isMaxOn (by obtain ⟨r, h1, h2⟩ := hc; exact ⟨r, h1, h2⟩) continuous_id.continuousOn
    have has : a < s := lt_of_le_of_ne ha.1.2 fun e => by
      have h1 : 2 * M * ‖u a‖ ≤ ‖v a‖ := ha.2
      rw [e] at h1
      nlinarith [pos s ⟨hts, le_rfl⟩]
    have hio : ∀ r ∈ Ioc a s, ‖v r‖ ≤ 2 * M * ‖u r‖ := fun r hr => by
      by_contra hn
      exact absurd (hmax (show r ∈ A from ⟨⟨ha.1.1.trans hr.1.le, hr.2⟩, (not_le.1 hn).le⟩)) (not_le.2 hr.1)
    have hcl : Icc a s ⊆ {r | ‖v r‖ ≤ 2 * M * ‖u r‖} := by
      rw [← closure_Ioc has.ne]
      exact closure_minimal hio (isClosed_le hv.cont.norm (continuous_const.mul hu.cont.norm))
    obtain ⟨z, hz, e⟩ := key a ha.1 fun r hr => hcl hr
    exact absurd (ratio a ha.1 z hz e) (not_lt.2 ha.2)
  obtain ⟨z, hz, e⟩ := key t ⟨le_rfl, hts⟩ fun r hr => (all r hr).le
  rw [e, show v s / ‖u s‖ * cexp z - v s / ‖u s‖ = v s / ‖u s‖ * (cexp z - 1) by ring, norm_mul, norm_div, norm_real, norm_norm]
  have h2 : ‖v s‖ / ‖u s‖ ≤ M := (div_le_iff₀ (pos s ⟨hts, le_rfl⟩)).2 hvs
  calc _ ≤ M * (2 * ‖z‖) := mul_le_mul h2 (Complex.norm_exp_sub_one_le (by linarith)) (norm_nonneg _) (by linarith)
    _ ≤ M * (2 * (36 * (M * (θ * K)))) := by gcongr
    _ = _ := by ring

end CriticalFK.P288.Ode
