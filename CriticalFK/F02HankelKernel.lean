import CriticalFK.F02Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Kernel bounds on the two rays of a Hankel contour about the singularity.
The ray has the form `z = 1 + s * u`, with `u.re ≥ c > 0`.
These are finite-index estimates, independent of any transfer theorem. -/

noncomputable section

open Complex

namespace CriticalFK.F02

/-- The elementary logarithmic estimate giving exponential decay on a ray. -/
theorem log_one_add_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  calc
    x / 2 ≤ 2 * x / (x + 2) := by
      apply (le_div_iff₀ (by linarith : 0 < x + 2)).2
      nlinarith
    _ ≤ Real.log (1 + x) := Real.le_log_one_add_of_nonneg hx

/-- The Cauchy kernel decays exponentially along each outward ray.
The same estimate applies to the conjugate ray. -/
theorem hankel_ray_kernel_bound {u : ℂ} {c s : ℝ} (n : ℕ)
    (hc : 0 < c) (hc' : c ≤ 1) (hu : c ≤ u.re)
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ‖((1 + (s : ℂ) * u) ^ (n + 1))⁻¹‖ ≤
      Real.exp (-((n + 1 : ℕ) : ℝ) * c * s / 2) := by
  have hcs : 0 ≤ c * s := mul_nonneg hc.le hs
  have hcs' : c * s ≤ 1 := (mul_le_mul_of_nonneg_right hc' hs).trans (by simpa using hs')
  have hre : 1 + c * s ≤ ‖1 + (s : ℂ) * u‖ := by
    calc
      1 + c * s ≤ (1 + (s : ℂ) * u).re := by
        simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith
      _ ≤ ‖1 + (s : ℂ) * u‖ := re_le_norm _
  have hp : 0 < 1 + c * s := by positivity
  have hn : 0 < ‖1 + (s : ℂ) * u‖ := hp.trans_le hre
  have hl : c * s / 2 ≤ Real.log ‖1 + (s : ℂ) * u‖ :=
    (log_one_add_lower hcs hcs').trans (Real.log_le_log hp hre)
  rw [norm_inv, norm_pow]
  calc
    (‖1 + (s : ℂ) * u‖ ^ (n + 1))⁻¹ =
        Real.exp (-((n + 1 : ℕ) : ℝ) * Real.log ‖1 + (s : ℂ) * u‖) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn]
    _ ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * c * s / 2) := by
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonpos_left hl
        (neg_nonpos.mpr (Nat.cast_nonneg (n + 1)) : -((n + 1 : ℕ) : ℝ) ≤ 0)
      nlinarith

/-- Rescale distance from the singularity by `n`. This bound is uniform
in `n`, which is the domination needed on the growing Hankel rays. -/
theorem hankel_scaled_ray_kernel_bound {u : ℂ} {c t : ℝ} {n : ℕ}
    (hn : 0 < n) (hc : 0 < c) (hc' : c ≤ 1) (hu : c ≤ u.re)
    (ht : 0 ≤ t) (ht' : t ≤ n) :
    ‖((1 + ((t / n : ℝ) : ℂ) * u) ^ (n + 1))⁻¹‖ ≤
      Real.exp (-c * t / 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (hankel_ray_kernel_bound n hc hc' hu (div_nonneg ht hn'.le)
    ((div_le_one hn').2 ht')).trans ?_
  apply Real.exp_le_exp.mpr
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / n := by
    rw [le_div_iff₀ hn']
    simp
  have hct : 0 ≤ c * t := mul_nonneg hc.le ht
  have hm := mul_le_mul_of_nonneg_right hn1 hct
  calc
    -((n + 1 : ℕ) : ℝ) * c * (t / n) / 2 =
        -(((n + 1 : ℕ) : ℝ) / n * (c * t)) / 2 := by ring
    _ ≤ -c * t / 2 := by linarith

/-- On the shrinking circle about 1, the Cauchy kernel stays uniformly
bounded. The deliberately loose constant also covers the first index `n = 2`. -/
theorem hankel_inner_kernel_bound {n : ℕ} (hn : 2 ≤ n) {w : ℂ}
    (hw : ‖w‖ ≤ 1 / (n : ℝ)) :
    ‖((1 + w) ^ (n + 1))⁻¹‖ ≤ Real.exp 4 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hx : (0 : ℝ) ≤ 1 / n := by positivity
  have hx' : (1 : ℝ) / n ≤ 1 / 2 := by
    exact one_div_le_one_div_of_le (by norm_num) hn'
  have htri : 1 ≤ ‖1 + w‖ + ‖w‖ := by
    simpa using (norm_sub_le (1 + w) w)
  have hnorm : 1 - 1 / (n : ℝ) ≤ ‖1 + w‖ := by linarith
  have hp : 0 < ‖1 + w‖ := by linarith
  have hinv : ‖1 + w‖⁻¹ ≤ 1 + 2 / (n : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ hp).2
    have hm := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 + 2 / (n : ℝ))
    have hsq : (1 / (n : ℝ)) ^ 2 ≤ (1 / (n : ℝ)) / 2 := by nlinarith
    simp only [div_eq_mul_inv, one_mul] at hm hsq ⊢
    nlinarith
  have hl : -(2 / (n : ℝ)) ≤ Real.log ‖1 + w‖ := by
    linarith [Real.one_sub_inv_le_log_of_pos hp]
  rw [norm_inv, norm_pow]
  calc
    (‖1 + w‖ ^ (n + 1))⁻¹ =
        Real.exp (-((n + 1 : ℕ) : ℝ) * Real.log ‖1 + w‖) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hp]
    _ ≤ Real.exp 4 := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonpos_left hl
        (neg_nonpos.mpr (Nat.cast_nonneg (n + 1)) : -((n + 1 : ℕ) : ℝ) ≤ 0)
      have he : -((n + 1 : ℕ) : ℝ) * -(2 / (n : ℝ)) = 2 + 2 / (n : ℝ) := by
        push_cast
        field_simp
      rw [he] at hm
      have htwo : 2 / (n : ℝ) ≤ 1 := (div_le_one hnp).mpr hn'
      linarith

end CriticalFK.F02
