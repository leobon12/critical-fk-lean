import CriticalFK.F10MomentSeries
import Mathlib.RingTheory.PowerSeries.Expand

/-! The exact convolution identity needed by the critical loop equation. -/
noncomputable section
open PowerSeries
open scoped BigOperators
namespace CriticalFK.F10

def evenLogSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => (2 / Real.pi) * logMoment (2 * n)

def oddLogSeries : PowerSeries ℝ :=
  PowerSeries.mk fun n => 2 * logMoment (2 * n + 1)

theorem evenLogSeries_expand :
    momentSeries 0 (2 / Real.pi) = expand 2 (by decide) evenLogSeries * X := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [momentSeries_coeff_succ, coeff_succ_mul_X, coeff_expand]
    by_cases hn : n % 2 = 0
    · have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
      rw [if_pos hn, if_pos hd, evenLogSeries, coeff_mk,
        show 2 * (n / 2) = n by omega]
    · have hd : ¬2 ∣ n := fun h => hn (Nat.mod_eq_zero_of_dvd h)
      rw [if_neg hn, if_neg hd]

theorem oddLogSeries_expand :
    momentSeries 1 2 = expand 2 (by decide) oddLogSeries * X ^ 2 := by
  ext n
  rcases n with _ | (_ | n)
  · simp [coeff_mul_X_pow']
  · simp [coeff_mul_X_pow', momentSeries]
  · rw [show n + 1 + 1 = n + 2 by omega, coeff_mul_X_pow,
      show n + 2 = (n + 1) + 1 by omega, momentSeries_coeff_succ, coeff_expand]
    by_cases hn : n % 2 = 0
    · have hd : 2 ∣ n := Nat.dvd_of_mod_eq_zero hn
      have hmod : (n + 1) % 2 = 1 := by omega
      rw [if_pos hmod, if_pos hd, oddLogSeries, coeff_mk,
        show 2 * (n / 2) = n by omega]
    · have hd : ¬2 ∣ n := fun h => hn (Nat.mod_eq_zero_of_dvd h)
      have hmod : (n + 1) % 2 ≠ 1 := by omega
      rw [if_neg hmod, if_neg hd]

theorem evenLogSeries_square : evenLogSeries ^ 2 = oddLogSeries := by
  have h := momentSeries_square
  rw [evenLogSeries_expand, oddLogSeries_expand, mul_pow, ← map_pow] at h
  have h' := PowerSeries.mul_X_pow_cancel h
  ext n
  simpa only [coeff_expand_mul] using congrArg (coeff (2 * n)) h'

theorem logMoment_convolution (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      ((2 / Real.pi) * logMoment (2 * k)) *
        ((2 / Real.pi) * logMoment (2 * (n - k)))) = 2 * logMoment (2 * n + 1) := by
  have h := congrArg (coeff n) evenLogSeries_square
  simp only [pow_two, coeff_mul, evenLogSeries, oddLogSeries, coeff_mk] at h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  exact h

theorem logMoment_loop_identity (n : ℕ) :
    2 * logMoment (2 * n + 2) - Real.pi * logMoment (2 * n + 3) =
      -(2 / Real.pi) * ∑ k ∈ Finset.range n,
        logMoment (2 * (k + 1)) * logMoment (2 * (n - k)) := by
  have h := logMoment_convolution (n + 1)
  have hfactor : (∑ k ∈ Finset.range (n + 1 + 1),
      (2 / Real.pi * logMoment (2 * k)) * (2 / Real.pi * logMoment (2 * (n + 1 - k)))) =
      (4 / Real.pi ^ 2) * ∑ k ∈ Finset.range (n + 2),
        logMoment (2 * k) * logMoment (2 * (n + 1 - k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hfactor, Finset.sum_range_succ, Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_cancel, Nat.sub_self, mul_zero, Nat.sub_zero,
    logMoment_zero, Nat.add_sub_add_right] at h
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at h
  field_simp [Real.pi_ne_zero] at h ⊢
  nlinarith

end CriticalFK.F10
