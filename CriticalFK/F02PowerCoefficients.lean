import CriticalFK.F02Coefficients
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Exact pure-power coefficients. These normalize the limiting Hankel
integral, including exponents where reciprocal Gamma vanishes. -/

noncomputable section

open Complex Filter Polynomial
open scoped Topology

namespace CriticalFK.F02

theorem coefficient_one_add_cpow (a : ℂ) (n : ℕ) :
    coefficient (fun z : ℂ => (1 + z) ^ a) n = Ring.choose a n := by
  have hp := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasFPowerSeriesAt
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) he
  simpa only [coefficient, binomialSeries, FormalMultilinearSeries.coeff_ofScalars] using hc

theorem coefficient_comp_neg (f : ℂ → ℂ) (n : ℕ) :
    coefficient (fun z => f (-z)) n = (-1 : ℂ) ^ n * coefficient f n := by
  simp only [coefficient, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, mul_div_assoc]

theorem multichoose_eq_prod_div (s : ℂ) (n : ℕ) :
    Ring.multichoose s n = (∏ j ∈ Finset.range n, (s + j)) / (n.factorial : ℂ) := by
  have hprod : (ascPochhammer ℕ n).smeval s = ∏ j ∈ Finset.range n, (s + j) := by
    rw [ascPochhammer_smeval_eq_eval]
    induction n with
    | zero => simp
    | succ n ih => simp [ascPochhammer_succ_right, ih, Finset.prod_range_succ]
  apply (eq_div_iff (by exact_mod_cast n.factorial_ne_zero)).mpr
  rw [mul_comm, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer, hprod]

theorem coefficient_one_sub_cpow (s : ℂ) (n : ℕ) :
    coefficient (fun z : ℂ => (1 - z) ^ (-s)) n =
      (∏ j ∈ Finset.range n, (s + j)) / (n.factorial : ℂ) := by
  have he : (fun z : ℂ => (1 - z) ^ (-s)) = (fun z : ℂ => (1 + -z) ^ (-s)) := by
    simp only [sub_eq_add_neg]
  rw [he, coefficient_comp_neg (fun z : ℂ => (1 + z) ^ (-s)),
    coefficient_one_add_cpow, Ring.choose_neg']
  simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [← mul_assoc, ← mul_pow]
  norm_num
  exact multichoose_eq_prod_div s n

def realPowerCoefficient (s : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, (s + j)) / (n.factorial : ℝ)

theorem coefficient_real_power (s : ℝ) (n : ℕ) :
    coefficient (fun z : ℂ => (1 - z) ^ (-(s : ℂ))) n = (realPowerCoefficient s n : ℂ) := by
  rw [coefficient_one_sub_cpow]
  simp [realPowerCoefficient]

end CriticalFK.F02
