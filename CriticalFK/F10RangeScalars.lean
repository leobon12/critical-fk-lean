import CriticalFK.F10TruncatedMGF
import Mathlib.Probability.Moments.IntegrableExpMul

/-! Scalar estimates for the cutoff in the endpoint-range argument. -/
noncomputable section
namespace CriticalFK.F10

theorem logarithmic_power_bound {B e : ℝ} (hB : 1 ≤ B) (he : 0 < e) :
    5 + 2 * Real.log B ≤ (5 + 2 / e) * B ^ e := by
  have hp := Real.one_le_rpow hB he.le
  have hl := Real.log_le_rpow_div (by linarith : 0 ≤ B) he
  calc
    _ ≤ 5 * B ^ e + 2 * (B ^ e / e) := by linarith
    _ = _ := by ring

theorem exponential_power_bound {d z p : ℝ} (hd : 0 < d) (hz : 0 < z) (hp : 0 < p) :
    ∃ J : ℝ, 0 < J ∧ ∀ B : ℝ, 1 ≤ B →
      Real.exp (-d * B ^ z) ≤ J * B ^ (-p) := by
  let r := p / z
  have hr : 0 < r := div_pos hp hz
  refine ⟨(r / d) ^ r, Real.rpow_pos_of_pos (div_pos hr hd) _, ?_⟩
  intro B hB
  have hBp : 0 < B := by linarith
  have hx : 0 < B ^ z := Real.rpow_pos_of_pos hBp _
  have h := ProbabilityTheory.rpow_abs_le_mul_max_exp_of_pos (B ^ z) hr.le hd
  rw [abs_of_pos hx, max_eq_left (Real.exp_le_exp.mpr (by nlinarith : -d * B ^ z ≤ d * B ^ z)),
    ← Real.rpow_mul hBp.le] at h
  have hzr : z * r = p := by dsimp [r]; field_simp
  rw [hzr] at h
  have heq : Real.exp (d * B ^ z) * Real.exp (-d * B ^ z) = 1 := by
    rw [← Real.exp_add, show d * B ^ z + -d * B ^ z = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * B ^ z)).le
  rw [mul_assoc, heq, mul_one] at hmul
  rw [Real.rpow_neg hBp.le]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hBp p)).mpr
  simpa only [mul_comm] using hmul

theorem range_cutoff_geometry {s B a : ℝ} (hs : 8 ≤ s) (hB : 1 ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    let T := s * Real.log s * B ^ a
    let N := ⌊T⌋₊
    1 ≤ N ∧ T / 2 ≤ (N : ℝ) ∧ (N : ℝ) ≤ T ∧
      Real.log ((N : ℝ) + 2) + 1 ≤ Real.log s * (5 + 2 * Real.log B) := by
  dsimp only
  let T := s * Real.log s * B ^ a
  let N := ⌊T⌋₊
  have hsp : 0 < s := by linarith
  have hBp : 0 < B := by linarith
  have hls : 1 / 2 ≤ Real.log s := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh
    exact hh.trans (Real.log_le_log (by norm_num) (by linarith))
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB
  have hBa := Real.one_le_rpow hB ha.le
  have hT : 2 ≤ T := by
    dsimp [T]
    have h1 : 4 ≤ s * Real.log s := by nlinarith
    nlinarith
  have hN : (N : ℝ) ≤ T := Nat.floor_le (by linarith)
  have hN' : T < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN1 : 1 ≤ N := by
    apply Nat.le_floor
    norm_num only [Nat.cast_one]
    change 1 ≤ T
    linarith
  refine ⟨hN1, by linarith, hN, ?_⟩
  have hlog : Real.log ((N : ℝ) + 2) ≤ Real.log (2 * s ^ 2 * B ^ a) := by
    apply Real.log_le_log (by positivity)
    have hlogs : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hsp).trans (by linarith)
    have hsq : T ≤ s ^ 2 * B ^ a := by
      dsimp [T]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_rpow hBp] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hl2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ s)
  have hla := mul_le_mul_of_nonneg_right ha1 hlB
  have hprod := mul_le_mul_of_nonneg_right hls hlB
  nlinarith

end CriticalFK.F10
