import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace CriticalFK.P07.Gaussian

theorem exp_mode_eq_pow (L : ℝ) (n : ℕ) :
    Real.exp (-2 * ((n : ℝ) + 1) * L) = Real.exp (-2 * L) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Summing the nonzero Dirichlet mode rates. -/
theorem summable_mode_decay {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℕ => Real.exp (-2 * ((n : ℝ) + 1) * L)) := by
  simp_rw [exp_mode_eq_pow, pow_succ]
  apply Summable.mul_right
  exact summable_geometric_of_lt_one (Real.exp_nonneg _) (by
    rw [Real.exp_lt_one_iff]
    linarith)

theorem tsum_mode_decay {L : ℝ} (hL : 0 < L) :
    (∑' n : ℕ, Real.exp (-2 * ((n : ℝ) + 1) * L)) =
      Real.exp (-2 * L) / (1 - Real.exp (-2 * L)) := by
  simp_rw [exp_mode_eq_pow, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (Real.exp_nonneg _)
    (by rw [Real.exp_lt_one_iff]; linarith)]
  ring

theorem exp_gap_le_half {L : ℝ} (hL : 1 ≤ L) : Real.exp (-2 * L) ≤ 1 / 2 := by
  have hex := Real.add_one_le_exp (2 * L)
  have hp : 0 < Real.exp (2 * L) := Real.exp_pos _
  rw [show -2 * L = -(2 * L) by ring, Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ hp).2
  linarith

theorem tsum_mode_decay_le {L : ℝ} (hL : 1 ≤ L) :
    (∑' n : ℕ, Real.exp (-2 * ((n : ℝ) + 1) * L)) ≤
      2 * Real.exp (-2 * L) := by
  rw [tsum_mode_decay (by linarith)]
  have hh := exp_gap_le_half hL
  have hp := Real.exp_pos (-2 * L)
  apply (div_le_iff₀ (by linarith : 0 < 1 - Real.exp (-2 * L))).2
  nlinarith

/-- The per-mode Hilbert–Schmidt estimates sum to the exponent in (6.3). -/
theorem mode_trace_bound {K L : ℝ} (hK : 0 ≤ K) (hL : 1 ≤ L) (m : ℕ)
    (s : ℕ → ℝ) (hs0 : ∀ n, 0 ≤ s n)
    (hs : ∀ n, s n ≤ K * (m : ℝ) * Real.exp (-2 * ((n : ℝ) + 1) * L)) :
    Summable s ∧ (∑' n, s n) ≤ 2 * K * (m : ℝ) * Real.exp (-2 * L) := by
  have hsum := (summable_mode_decay (by linarith : 0 < L)).mul_left (K * (m : ℝ))
  have hss := Summable.of_nonneg_of_le hs0 hs hsum
  refine ⟨hss, (hss.tsum_le_tsum hs hsum).trans ?_⟩
  rw [tsum_mul_left]
  calc
    K * (m : ℝ) * ∑' n : ℕ, Real.exp (-2 * ((n : ℝ) + 1) * L) ≤
        K * (m : ℝ) * (2 * Real.exp (-2 * L)) :=
      mul_le_mul_of_nonneg_left (tsum_mode_decay_le hL) (by positivity)
    _ = _ := by ring

end CriticalFK.P07.Gaussian
