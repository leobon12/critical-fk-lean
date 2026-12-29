import CriticalFK.F10LogBeta
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Quantitative bounds for the positive part of the spectral moments. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace CriticalFK.F10

theorem one_sub_pow_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x) ^ n) = 1 / (n + 1) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ))
    (b := 1) (f := fun x : ℝ => -((1 - x) ^ (n + 1) / (n + 1)))
    (f' := fun x : ℝ => (1 - x) ^ n) (by norm_num) (by fun_prop)
    (fun x _ => by convert! (hasDerivAt_one_sub_pow_div n x).neg using 1 <;> simp)
    ((by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ n)).intervalIntegrable 0 1)
  simpa using h

theorem weighted_beta_integral (n : ℕ) :
    (∫ x in (0 : ℝ)..1, x * (1 - x) ^ n) = 1 / ((n + 1) * (n + 2)) := by
  have hI (m : ℕ) : IntervalIntegrable (fun x : ℝ => (1 - x) ^ m) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => (1 - x) ^ m)).intervalIntegrable 0 1
  have heq : (fun x : ℝ => x * (1 - x) ^ n) =
      fun x : ℝ => (1 - x) ^ n - (1 - x) ^ (n + 1) := by
    funext x
    rw [pow_succ]
    ring
  rw [heq, intervalIntegral.integral_sub (hI n) (hI (n + 1)),
    one_sub_pow_integral, one_sub_pow_integral]
  push_cast
  field_simp
  ring

def positiveMomentCore (a : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x * (1 - x) ^ n *
    (Real.log a - Real.log x + Real.log (1 + Real.sqrt (1 - (x / a) ^ 2)))

theorem spectral_log_correction_bounds {a x : ℝ} (ha : 1 ≤ a) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.log (1 + Real.sqrt (1 - (x / a) ^ 2)) ∧
      Real.log (1 + Real.sqrt (1 - (x / a) ^ 2)) ≤ Real.log 2 := by
  constructor
  · exact Real.log_nonneg (by linarith [Real.sqrt_nonneg (1 - (x / a) ^ 2)])
  · apply Real.log_le_log (by positivity)
    have h : Real.sqrt (1 - (x / a) ^ 2) ≤ 1 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · norm_num
      · nlinarith [sq_nonneg (x / a)]
    linarith

theorem positiveMomentCore_bounds {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    ((∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1)) - 1 + Real.log a) /
        ((n + 1) * (n + 2)) ≤ positiveMomentCore a n ∧
    positiveMomentCore a n ≤
      ((∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1)) - 1 + Real.log a + Real.log 2) /
        ((n + 1) * (n + 2)) := by
  let P : ℝ → ℝ := fun x => x * (1 - x) ^ n
  let R : ℝ → ℝ := fun x => Real.log (1 + Real.sqrt (1 - (x / a) ^ 2))
  have hP : Continuous P := by fun_prop
  have hR : Continuous R := by
    apply Continuous.log
    · fun_prop
    · intro x
      dsimp
      linarith [Real.sqrt_nonneg (1 - (x / a) ^ 2)]
  have hlog : IntervalIntegrable (fun x => P x * (-Real.log x)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_log'.neg.continuousOn_mul hP.continuousOn
  have hconst : IntervalIntegrable (fun x => P x * Real.log a) volume 0 1 :=
    (hP.mul_const (Real.log a)).intervalIntegrable 0 1
  have hrem : IntervalIntegrable (fun x => P x * R x) volume 0 1 :=
    (hP.mul hR).intervalIntegrable 0 1
  have heq : positiveMomentCore a n =
      (∫ x in (0 : ℝ)..1, P x * (-Real.log x)) +
        (∫ x in (0 : ℝ)..1, P x * Real.log a) +
        (∫ x in (0 : ℝ)..1, P x * R x) := by
    rw [← intervalIntegral.integral_add hlog hconst,
      ← intervalIntegral.integral_add (hlog.add hconst) hrem]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp [positiveMomentCore, P, R]
    ring
  have hrembounds : 0 ≤ (∫ x in (0 : ℝ)..1, P x * R x) ∧
      (∫ x in (0 : ℝ)..1, P x * R x) ≤ Real.log 2 / ((n + 1) * (n + 2)) := by
    constructor
    · apply intervalIntegral.integral_nonneg (by norm_num)
      intro x hx
      exact mul_nonneg (mul_nonneg hx.1 (pow_nonneg (by linarith [hx.2]) n))
        (spectral_log_correction_bounds ha hx).1
    · calc
        _ ≤ ∫ x in (0 : ℝ)..1, P x * Real.log 2 := by
          apply intervalIntegral.integral_mono_on (by norm_num) hrem
            ((hP.mul_const _).intervalIntegrable 0 1)
          intro x hx
          exact mul_le_mul_of_nonneg_left (spectral_log_correction_bounds ha hx).2
            (mul_nonneg hx.1 (pow_nonneg (by linarith [hx.2]) n))
        _ = _ := by rw [intervalIntegral.integral_mul_const, weighted_beta_integral]; ring
  rw [heq]
  change _ ≤ _ ∧ _ ≤ _
  dsimp only [P] at *
  rw [weighted_log_beta_integral, intervalIntegral.integral_mul_const, weighted_beta_integral]
  have hprod := mul_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) * (n + 2)) hrembounds.1
  constructor <;> field_simp at * <;> nlinarith [hrembounds.1, hrembounds.2]

end CriticalFK.F10
