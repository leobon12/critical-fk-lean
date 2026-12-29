import CriticalFK.F02Definitions
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Cauchy coefficient formulas and the exact twice-differentiation identity
needed to pass from display (3.6) to the partition function in (3.2). -/

noncomputable section

open Complex Metric
open scoped Interval

namespace CriticalFK.F02

/-- Coefficients are the usual Cauchy integrals on every permitted circle. -/
theorem coefficient_cauchy {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (n : ℕ) :
    coefficient f n = (2 * Real.pi * I)⁻¹ *
      ∮ z in C(0, r), f z / z ^ (n + 1) := by
  have h := hf.circleIntegral_one_div_sub_center_pow_smul hr n
  simp only [sub_zero, smul_eq_mul, one_div, ← div_eq_inv_mul] at h
  rw [h, coefficient]
  field_simp

/-- A regular part on a disc of radius greater than one has exponentially
small coefficients. This quantitative estimate precedes any asymptotic use. -/
theorem coefficient_norm_le {f : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall 0 r))
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖coefficient f n‖ ≤ M / r ^ n := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hf.mono closure_ball_subset_closedBall).diffContOnCl hM
  rw [coefficient, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).2
  simpa only [mul_div_assoc, mul_comm (n.factorial : ℝ) M,
    div_mul_eq_mul_div] using h

/-- Exact coefficient identity; no asymptotic replacement of `n + 2` by `n`
has been made. It holds even before imposing analyticity. -/
theorem coefficient_deriv_two (f : ℂ → ℂ) (n : ℕ) :
    coefficient (deriv (deriv f)) n =
      ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) * coefficient f (n + 2) := by
  simp only [coefficient, show n + 2 = (n + 1) + 1 by omega,
    iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn2 : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  field_simp

/-- Linearity in a scalar does not require extra regularity hypotheses. -/
theorem coefficient_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    coefficient (fun z => c * f z) n = c * coefficient f n := by
  simp only [coefficient, iteratedDeriv_const_mul_field, mul_div_assoc]

/-- Subtraction is legitimate for analytic germs. -/
theorem coefficient_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    coefficient (fun z => f z - g z) n = coefficient f n - coefficient g n := by
  simp only [coefficient, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

/-- The residue used in the power-exponent `-1` Hankel calculation is 1.
This only evaluates the circular part, not the unbounded contour. -/
theorem normalized_exp_residue {r : ℝ} (hr : 0 < r) :
    (2 * Real.pi * I)⁻¹ * (∮ z in C(0, r), exp z / z) = 1 := by
  simpa [coefficient] using
    (coefficient_cauchy hr differentiable_exp.differentiableOn 0).symm

end CriticalFK.F02
