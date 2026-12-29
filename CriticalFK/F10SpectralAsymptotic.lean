import CriticalFK.F10SpectralSplit
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Normed

/-! The logarithmic asymptotic of the explicit spectral candidate. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace CriticalFK.F10

theorem harmonic_sum_real (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) = harmonic n := by
  simp [harmonic, Rat.cast_sum, div_eq_mul_inv]

theorem shifted_harmonic_log_ratio :
    Tendsto (fun n : ℕ => (harmonic (n + 2) : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hH := (tendsto_add_atTop_iff_nat 2).mpr Real.tendsto_harmonic_sub_log
  have hL := (Real.tendsto_log_comp_add_sub_log 2).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hzero := (hH.add hL).div_atTop hlog
  have h := hzero.add_const 1
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnlog := (Real.log_pos hn1).ne'
  simp only [Function.comp_apply]
  push_cast
  field_simp
  ring

theorem beta_log_main_limit (c : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      ((harmonic (n + 2) : ℝ) + c) / ((n + 1) * (n + 2))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := shifted_harmonic_log_ratio.add (hlog.const_div_atTop c)
  have h₂ := (tendsto_natCast_div_add_atTop (1 : ℝ)).mul
    (tendsto_natCast_div_add_atTop (2 : ℝ))
  have h := h₁.mul h₂
  norm_num only [add_zero, one_mul] at h
  convert h using 1
  funext n
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem positiveMomentCore_asymptotic {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * positiveMomentCore a n)
      atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (beta_log_main_limit (Real.log a - 1))
    (beta_log_main_limit (Real.log a + Real.log 2 - 1))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos : 0 ≤ (n : ℝ) ^ 2 / Real.log n := by positivity [Real.log_pos hn1]
    have h := mul_le_mul_of_nonneg_left (positiveMomentCore_bounds ha n).1 hpos
    rw [harmonic_sum_real] at h
    convert h using 1 <;> ring
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos : 0 ≤ (n : ℝ) ^ 2 / Real.log n := by positivity [Real.log_pos hn1]
    have h := mul_le_mul_of_nonneg_left (positiveMomentCore_bounds ha n).2 hpos
    rw [harmonic_sum_real] at h
    convert h using 1 <;> ring

theorem spectralMoment_asymptotic {a : ℝ} (ha : 1 ≤ a) (ha2 : a < 2) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * spectralMoment a n)
      atTop (𝓝 (2 / a ^ 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by linarith : 0 ≤ a - 1) (by linarith : a - 1 < 1)).div_atTop hlog
  have herr : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      (spectralMoment a n - (2 / a ^ 2) * positiveMomentCore a n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hexp
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hpos : 0 ≤ (n : ℝ) ^ 2 / Real.log n := by positivity [Real.log_pos hn1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
    calc
      _ ≤ ((n : ℝ) ^ 2 / Real.log n) * (a - 1) ^ n :=
        mul_le_mul_of_nonneg_left (spectralMoment_core_error ha n) hpos
      _ = _ := by ring
  have hmain := (positiveMomentCore_asymptotic ha).const_mul (2 / a ^ 2)
  have h := herr.add hmain
  norm_num only [mul_one, zero_add] at h
  convert h using 1
  funext n
  ring

theorem criticalMoment_asymptotic :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * criticalMoment n)
      atTop (𝓝 (8 / Real.pi ^ 2)) := by
  have h := spectralMoment_asymptotic
    (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2)
    (by linarith [Real.pi_lt_four] : Real.pi / 2 < 2)
  have heq : 2 / (Real.pi / 2) ^ 2 = 8 / Real.pi ^ 2 := by ring
  rw [heq] at h
  exact h

end CriticalFK.F10
