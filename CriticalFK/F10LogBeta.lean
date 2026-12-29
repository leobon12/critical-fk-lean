import CriticalFK.F10DiskDensity
import Mathlib.NumberTheory.Harmonic.Defs

/-! Exact beta-logarithm integrals for the critical coefficient asymptotic. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace CriticalFK.F10

theorem one_sub_pow_eq_mul_geometric (N : ℕ) (x : ℝ) :
    1 - (1 - x) ^ N = x * ∑ k ∈ Finset.range N, (1 - x) ^ k := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, pow_succ]; nlinarith

def logBetaPrimitive (n : ℕ) (x : ℝ) : ℝ :=
  -((1 - (1 - x) ^ (n + 1)) * Real.log x) / (n + 1) -
    (∑ k ∈ Finset.range (n + 1), (1 - x) ^ (k + 1) / (k + 1)) / (n + 1)

theorem logBetaPrimitive_continuous (n : ℕ) : Continuous (logBetaPrimitive n) := by
  have heq : logBetaPrimitive n = fun x : ℝ =>
      -(x * Real.log x * ∑ k ∈ Finset.range (n + 1), (1 - x) ^ k) / (n + 1) -
        (∑ k ∈ Finset.range (n + 1), (1 - x) ^ (k + 1) / (k + 1)) / (n + 1) := by
    funext x
    unfold logBetaPrimitive
    rw [one_sub_pow_eq_mul_geometric]
    ring
  rw [heq]
  apply Continuous.sub
  · apply Continuous.div_const
    apply Continuous.neg
    exact Real.continuous_mul_log.mul (by fun_prop)
  · fun_prop

theorem hasDerivAt_one_sub_pow_div (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (k + 1) / (k + 1)) (-(1 - x) ^ k) x := by
  convert! (((hasDerivAt_id x).const_sub 1).pow (k + 1)).div_const (k + 1 : ℝ) using 1 <;>
    simp
  field_simp

theorem hasDerivAt_logBetaPrimitive (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logBetaPrimitive n) (-((1 - x) ^ n) * Real.log x) x := by
  have hA : HasDerivAt (fun x : ℝ => 1 - (1 - x) ^ (n + 1))
      ((n + 1 : ℝ) * (1 - x) ^ n) x := by
    convert! (((hasDerivAt_id x).const_sub 1).pow (n + 1)).const_sub 1 using 1 <;> simp
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (1 - x) ^ (k + 1) / (k + 1))
      (-(∑ k ∈ Finset.range (n + 1), (1 - x) ^ k)) x := by
    convert! HasDerivAt.sum (fun k (_ : k ∈ Finset.range (n + 1)) =>
      hasDerivAt_one_sub_pow_div k x) using 1
    · ext y
      simp
    · simp
  have hd := (((hA.mul (Real.hasDerivAt_log hx.ne')).neg).div_const (n + 1 : ℝ)).sub
    (hsum.div_const (n + 1 : ℝ))
  convert! hd using 1
  rw [one_sub_pow_eq_mul_geometric]
  field_simp
  ring

theorem log_beta_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, -((1 - x) ^ n) * Real.log x) =
      (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k + 1)) / (n + 1) := by
  have hI : IntervalIntegrable (fun x : ℝ => -((1 - x) ^ n) * Real.log x) volume 0 1 := by
    apply IntervalIntegrable.continuousOn_mul
    · exact intervalIntegral.intervalIntegrable_log'
    · fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    (logBetaPrimitive_continuous n).continuousOn
    (fun x hx => hasDerivAt_logBetaPrimitive n hx.1) hI]
  simp [logBetaPrimitive]

theorem weighted_log_beta_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ n * (-Real.log x)) =
      ((∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1)) - 1) /
        ((n + 1) * (n + 2)) := by
  have hI (m : ℕ) : IntervalIntegrable (fun x : ℝ => -((1 - x) ^ m) * Real.log x) volume 0 1 := by
    apply IntervalIntegrable.continuousOn_mul
    · exact intervalIntegral.intervalIntegrable_log'
    · fun_prop
  have heq : (fun x : ℝ => x * (1 - x) ^ n * (-Real.log x)) =
      fun x : ℝ => (-((1 - x) ^ n) * Real.log x) - (-((1 - x) ^ (n + 1)) * Real.log x) := by
    funext x
    rw [pow_succ]
    ring
  rw [heq, intervalIntegral.integral_sub (hI n) (hI (n + 1)), log_beta_integral,
    log_beta_integral]
  have hsum : (∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1)) =
      (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k + 1)) + 1 / (n + 2) := by
    rw [show n + 2 = (n + 1) + 1 by omega, Finset.sum_range_succ]
    push_cast
    ring
  rw [hsum]
  push_cast
  field_simp
  ring

end CriticalFK.F10
