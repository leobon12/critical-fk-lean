import CriticalFK.F10TailEnvelope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Uniform bounds for the floor interpolation of logarithmic lattice tails. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

theorem floor_scaled_bounds {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (⌊t * N⌋₊ : ℝ) / N ∧ (⌊t * N⌋₊ : ℝ) / N ≤ t := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨by positivity, (div_le_iff₀ hNp).mpr ?_⟩
  exact Nat.floor_le (by positivity)

theorem floor_scaled_lower {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 1 ≤ t) :
    t / 2 ≤ (⌊t * N⌋₊ : ℝ) / N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hf := Nat.lt_floor_add_one (t * N)
  apply (le_div_iff₀ (by linarith : (0 : ℝ) < N)).mpr
  nlinarith

theorem floor_scaled_lower_of_two_le {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : 2 ≤ t * N) : t / 2 ≤ (⌊t * N⌋₊ : ℝ) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hf := Nat.lt_floor_add_one (t * N)
  apply (le_div_iff₀ hNr).mpr
  nlinarith

theorem floor_log_bound_small {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log ((⌊t * N⌋₊ : ℝ) + 2) ≤ 2 * Real.log N := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hf := Nat.floor_le (by positivity : 0 ≤ t * (N : ℝ))
  calc
    _ ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
    _ = Real.log 2 + Real.log N := Real.log_mul (by norm_num) (by positivity)
    _ ≤ _ := by have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr; linarith

theorem floor_log_bound_large {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    Real.log ((⌊t * N⌋₊ : ℝ) + 2) / Real.log N ≤
      1 + Real.log (t + 1) / Real.log 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlN2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr
  have hf := Nat.floor_le (by positivity : 0 ≤ t * (N : ℝ))
  have hlog : Real.log ((⌊t * N⌋₊ : ℝ) + 2) ≤
      Real.log N + Real.log (t + 1) := by
    rw [← Real.log_mul (by positivity : (N : ℝ) ≠ 0) (by positivity : t + 1 ≠ 0)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  calc
    _ ≤ (Real.log N + Real.log (t + 1)) / Real.log N := div_le_div_of_nonneg_right hlog hlN.le
    _ = 1 + Real.log (t + 1) / Real.log N := by rw [add_div, div_self hlN.ne']
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ t + 1)) hl2 hlN2)

theorem logarithmic_tail_integrable :
    IntegrableOn (fun t : ℝ => (1 + Real.log (t + 1) / Real.log 2) / t ^ 2) (Ioi 1) := by
  let C : ℝ := 1 + (Real.log 2 + 2) / Real.log 2
  have hc : 0 ≤ C := by dsimp [C]; positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hpow : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  apply (hpow.const_mul C).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 1 < t at ht
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hroot : 1 ≤ t ^ (1 / 2 : ℝ) := Real.one_le_rpow ht.le (by norm_num)
  have hlog : Real.log (t + 1) ≤ Real.log 2 + 2 * t ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ Real.log (2 * t) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log t := Real.log_mul (by norm_num) ht0.ne'
      _ ≤ _ := by have := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have hb : 1 + Real.log (t + 1) / Real.log 2 ≤ C * t ^ (1 / 2 : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hl2).mp
    dsimp [C]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hroot hl2.le]
  have heq : C * t ^ (-(3 / 2 : ℝ)) = C * t ^ (1 / 2 : ℝ) / t ^ 2 := by
    rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub ht0]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity [Real.log_nonneg (by linarith : 1 ≤ t + 1)]), heq]
  exact div_le_div_of_nonneg_right hb (sq_nonneg _)

end CriticalFK.F10
