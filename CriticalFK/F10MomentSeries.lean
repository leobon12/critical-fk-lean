import CriticalFK.F10LogMoments
import Mathlib.RingTheory.PowerSeries.Derivative

/-! Formal differential equations for the two parity classes of log moments. -/
noncomputable section
open PowerSeries
open scoped PowerSeries
namespace CriticalFK.F10

def momentSeries (e : ℕ) (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => if k % 2 = e then c * logMoment k else 0

@[simp] theorem momentSeries_coeff_zero (e : ℕ) (c : ℝ) :
    coeff 0 (momentSeries e c) = 0 := by simp [momentSeries]

@[simp] theorem momentSeries_coeff_succ (e k : ℕ) (c : ℝ) :
    coeff (k + 1) (momentSeries e c) = if k % 2 = e then c * logMoment k else 0 := by
  simp [momentSeries]

def momentDifferential (f : PowerSeries ℝ) : PowerSeries ℝ :=
  (1 - X ^ 2) * derivative (derivative f) - X * derivative f

theorem coeff_momentDifferential (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (momentDifferential f) =
      ((n + 2 : ℝ) * (n + 1)) * coeff (n + 2) f - (n : ℝ) ^ 2 * coeff n f := by
  unfold momentDifferential
  rw [sub_mul, one_mul, map_sub, map_sub]
  rw [coeff_derivative, coeff_derivative]
  cases n with
  | zero => simp [coeff_X_pow_mul']; ring
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    cases n with
    | zero => simp [coeff_X_pow_mul']; ring
    | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega, coeff_X_pow_mul,
        coeff_derivative, coeff_derivative]
      push_cast
      ring

theorem momentSeries_differential (e : ℕ) (c : ℝ) :
    momentDifferential (momentSeries e c) = C (if 1 = e then c else 0) := by
  ext n
  rw [coeff_momentDifferential]
  cases n with
  | zero => simp [momentSeries_coeff_succ, logMoment_one]; split_ifs <;> ring
  | succ n =>
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, momentSeries_coeff_succ,
      momentSeries_coeff_succ]
    have hmod : (n + 2) % 2 = n % 2 := by omega
    rw [hmod]
    simp only [coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    split_ifs with he
    · rw [logMoment_recurrence]
      push_cast
      field_simp
      ring
    · ring

theorem momentDifferential_unique {f g : PowerSeries ℝ}
    (hD : momentDifferential f = momentDifferential g)
    (h0 : coeff 0 f = coeff 0 g) (h1 : coeff 1 f = coeff 1 g) : f = g := by
  ext n
  induction n using Nat.twoStepInduction with
  | zero => exact h0
  | one => exact h1
  | more n ih _ =>
    have h := congrArg (coeff n) hD
    rw [coeff_momentDifferential, coeff_momentDifferential, ih] at h
    have hn : ((n + 2 : ℝ) * (n + 1)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linarith

theorem momentSeries_square : (momentSeries 0 (2 / Real.pi)) ^ 2 = momentSeries 1 2 := by
  let A := momentSeries 0 (2 / Real.pi)
  have hA : momentDifferential A = 0 := by
    simpa [A] using momentSeries_differential 0 (2 / Real.pi)
  have hA0 : constantCoeff A = 0 := by simp [A, momentSeries]
  have hA1 : constantCoeff (derivative A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simp [A, momentSeries, logMoment_zero, Real.pi_ne_zero]
  have hinvariant : (1 - X ^ 2) * (derivative A) ^ 2 = 1 := by
    apply PowerSeries.derivative.ext
    · rw [derivative_one]
      simp only [Derivation.leibniz, map_sub, derivative_one, derivative_pow,
        derivative_X, smul_eq_mul]
      norm_num only [Nat.reduceSub, pow_one, mul_one, zero_sub]
      unfold momentDifferential at hA
      linear_combination 2 * derivative A * hA
    · simp [hA1]
  have hsquare : momentDifferential (A ^ 2) = 2 := by
    have hd : derivative (A ^ 2) = 2 * A * derivative A := by
      simp [derivative_pow, mul_assoc]
    have hdd : derivative (derivative (A ^ 2)) =
        2 * (derivative A) ^ 2 + 2 * A * derivative (derivative A) := by
      rw [hd]
      have hd2 : derivative (2 : PowerSeries ℝ) = 0 := derivative.map_natCast 2
      simp only [Derivation.leibniz, smul_eq_mul, hd2, mul_zero, add_zero]
      ring
    unfold momentDifferential
    rw [hdd, hd]
    unfold momentDifferential at hA
    linear_combination 2 * A * hA + 2 * hinvariant
  apply momentDifferential_unique
  · rw [show momentSeries 0 (2 / Real.pi) = A from rfl, hsquare,
      momentSeries_differential]
    norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]
    ring
  · simp only [coeff_zero_eq_constantCoeff_apply, map_pow, hA0]
    simp [A, momentSeries]
  · rw [show momentSeries 0 (2 / Real.pi) = A from rfl, coeff_one_pow, hA0]
    simp [momentSeries]

end CriticalFK.F10
