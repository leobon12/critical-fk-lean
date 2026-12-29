import CriticalFK.S03StatementsCombinatorics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Real Filter Set
open scoped Topology
namespace CriticalFK.P70
open S03

theorem units_constants :
    0 < X ∧ 0 < cStar ∧ X ^ 2 = 1 / 32 ∧ cStar ^ 2 = 8 ∧ cStar * X = 1 / 2 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have hs : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 8, Real.sqrt_nonneg 2]
  refine ⟨by unfold X; positivity, by unfold cStar F03.cStar; positivity, ?_, h8, ?_⟩
  · dsimp [X]
    rw [div_pow, mul_pow, h2]
    norm_num
  · dsimp [cStar, F03.cStar, X]
    rw [hs]
    field_simp
    norm_num

theorem units_positive (n : ℕ) (hn : 2 ≤ n) : 0 < B n ∧ 0 < v n := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := lt_trans zero_lt_one hn1
  have hl := Real.log_pos hn1
  constructor <;> dsimp [B, v] <;> positivity

theorem B_tendsto : Tendsto B atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ((Real.tendsto_sqrt_atTop.comp hn).const_mul_atTop
    (by positivity : (0 : ℝ) < 2 / π)).atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hn)

theorem B_div_tendsto : Tendsto (fun n : ℕ => B n / n) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hh' : Tendsto (fun n : ℕ => Real.log n / Real.sqrt n) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using hh.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hh'' := hh'.const_mul (2 / π)
  simp only [mul_zero] at hh''
  apply hh''.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.sq_sqrt hn0.le
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn0)
  dsimp [B]
  field_simp
  rw [hs]

theorem v_tendsto : Tendsto S03.v atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => log (n : ℝ) ^ 2 / (n : ℝ) ^ 2) atTop (𝓝 0)
  have hh := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  simpa [div_pow, Function.comp_def] using hh.pow 2

theorem volume_scale_strictAnti :
    StrictAntiOn (fun p : ℝ => log p ^ 2 / p ^ 2) (Ioi (exp 1)) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := (exp_pos 1).trans hx
  have hy0 : 0 < y := (exp_pos 1).trans hy
  have hl : 1 < log x := by rwa [lt_log_iff_exp_lt hx0]
  have hdiv : 0 < y / x - 1 := sub_pos.mpr ((one_lt_div hx0).2 hxy)
  have hlog : log y / y < log x / x := by
    rw [div_lt_iff₀ hy0, ← sub_lt_sub_iff_right (log x)]
    calc
      log y - log x = log (y / x) := by rw [log_div hy0.ne' hx0.ne']
      _ ≤ y / x - 1 := log_le_sub_one_of_pos (div_pos hy0 hx0)
      _ < log x * (y / x - 1) := by nlinarith
      _ = log x / x * y - log x := by ring
  have hy1 : 1 < y := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).trans hy
  have hly : 0 ≤ log y / y := (div_pos (log_pos hy1) hy0).le
  dsimp only
  rw [← div_pow, ← div_pow]
  nlinarith

theorem U3_units_of : CriticalFK.S03.U3_units :=
  ⟨units_constants.1, units_constants.2.1, units_constants.2.2.1,
    units_constants.2.2.2.1, units_constants.2.2.2.2, units_positive,
    B_tendsto, B_div_tendsto, v_tendsto, volume_scale_strictAnti⟩

#print axioms U3_units_of
end CriticalFK.P70
