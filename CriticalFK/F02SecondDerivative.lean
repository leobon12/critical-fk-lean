import CriticalFK.F02Coefficients
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The coefficient-level integration step used after singularity transfer
in Lemma 3.4. This is independent of the transfer theorem. -/

noncomputable section

open Complex Filter
open scoped Topology

namespace CriticalFK.F02

theorem log_nat_shift_ratio (k : ℕ) :
    Tendsto (fun n : ℕ => Real.log (n + k) / Real.log n) atTop (𝓝 1) := by
  have hd : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + k) - Real.log n)
      atTop (𝓝 0) :=
    (Real.tendsto_log_comp_add_sub_log k).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => 1 +
      (Real.log ((n : ℝ) + k) - Real.log n) / Real.log n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).add
      (hd.div_atTop hl)
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnp : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnlog : Real.log n ≠ 0 := ne_of_gt (Real.log_pos hnp)
  field_simp
  ring

/-- The passage from coefficients of the second derivative to coefficients
of the function preserves the constant, and supplies the factor `n⁻²`. -/
theorem second_derivative_coefficient_limit {f : ℂ → ℂ} {c : ℂ}
    (h : Tendsto (fun n => coefficient (deriv (deriv f)) n * (Real.log n : ℂ) ^ 2)
      atTop (𝓝 c)) :
    Tendsto (fun n => coefficient f n * (n : ℂ) ^ 2 * (Real.log n : ℂ) ^ 2)
      atTop (𝓝 c) := by
  have hr : Tendsto (fun n : ℕ => ((n : ℂ) + 2) / (n + 1)) atTop (𝓝 1) := by
    have ht' : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℂ) + 1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    apply ht'.congr'
    filter_upwards [] with n
    have hn : (n : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by omega : n + 1 ≠ 0)
    field_simp
    ring
  have hl : Tendsto (fun n : ℕ => (Real.log ((n : ℝ) + 2) : ℂ) / (Real.log n : ℂ))
      atTop (𝓝 1) := by
    simpa only [Nat.cast_ofNat, ofReal_div, ofReal_one] using
      (log_nat_shift_ratio 2).ofReal
  have ht := (h.mul hr).mul (hl.pow 2)
  have ht' : Tendsto
      (fun n => (coefficient (deriv (deriv f)) n * (Real.log n : ℂ) ^ 2) *
        (((n : ℂ) + 2) / (n + 1)) *
        ((Real.log ((n : ℝ) + 2) : ℂ) / (Real.log n : ℂ)) ^ 2)
      atTop (𝓝 c) := by simpa using ht
  apply (tendsto_add_atTop_iff_nat 2).1
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hnp : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnlog : (Real.log n : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (ne_of_gt (Real.log_pos hnp))
  rw [coefficient_deriv_two]
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hn1, hnlog]

end CriticalFK.F02
