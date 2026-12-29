import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # P143, part 8. Two elementary sums -/

open Finset

namespace CriticalFK.P143

lemma sum_inv_sqrt (n : ℕ) : ∑ i ∈ range n, 1 / √((i : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : 0 < √((n : ℝ) + 1) := by positivity
    have h2 : (√((n : ℝ) + 1)) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have h3 : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt (by positivity)
    have h4 : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    push_cast
    linarith

lemma sum_inv_three_halves {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    ∑ i ∈ range n, 1 / (((L + i : ℕ) : ℝ) * √((L + i : ℕ) : ℝ)) ≤ 4 / √L - 4 / √((L + n : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    set a : ℝ := ((L + n : ℕ) : ℝ) with ha
    have ha1 : 1 ≤ a := by rw [ha]; exact_mod_cast (by omega : 1 ≤ L + n)
    have e : ((L + (n + 1) : ℕ) : ℝ) = a + 1 := by rw [ha]; push_cast; ring
    rw [e]
    set s := √a with hs
    set t := √(a + 1) with ht
    have hs2 : s ^ 2 = a := Real.sq_sqrt (by linarith)
    have ht2 : t ^ 2 = a + 1 := Real.sq_sqrt (by linarith)
    have hsp : 0 < s := Real.sqrt_pos.2 (by linarith)
    have hst : s < t := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have htp : 0 < t := hsp.trans hst
    -- `t (s + t) ≤ 4 a`
    have ht32 : t ≤ 3 / 2 * s := by nlinarith
    have h1 : t * (t + s) ≤ 4 * s ^ 2 := by nlinarith
    have h2 : (t - s) * (t + s) = 1 := by nlinarith
    have key : 1 / (a * s) ≤ 4 / s - 4 / t := by
      rw [div_sub_div _ _ hsp.ne' htp.ne', div_le_div_iff₀ (by positivity) (by positivity), ← hs2]
      have h3 : t ≤ 4 * s ^ 2 * (t - s) := by
        have : t * ((t + s) * (t - s)) ≤ 4 * s ^ 2 * (t - s) := by
          nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hst.le)]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hsp.le]
    linarith

end CriticalFK.P143
