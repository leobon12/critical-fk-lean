import CriticalFK.F10RangeScalars

/-! Cutoff ratios, before converting logarithmic losses to powers. -/
noncomputable section
namespace CriticalFK.F10

theorem range_cutoff_ratios {s n B a : ℝ} (hs : 8 ≤ s) (hn : 0 ≤ n) (hns : n ≤ s)
    (hB : 1 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1) :
    let N := ⌊s * Real.log s * B ^ a⌋₊
    n * (Real.log ((N : ℝ) + 2) + 1) / N ≤ 2 * (5 + 2 * Real.log B) / B ^ a ∧
    n * (Real.log ((N : ℝ) + 2) + 1) / (N : ℝ) ^ 2 ≤
      4 * (5 + 2 * Real.log B) / (s * Real.log s * (B ^ a) ^ 2) := by
  dsimp only
  let N := ⌊s * Real.log s * B ^ a⌋₊
  obtain ⟨hN1, hlo, hhi, hlog⟩ := range_cutoff_geometry hs hB ha ha1
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsp : 0 < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hBp : 0 < B := by linarith
  have hP : 0 < B ^ a := Real.rpow_pos_of_pos hBp _
  have hf : 0 ≤ 5 + 2 * Real.log B := by linarith [Real.log_nonneg hB]
  have hnum : n * (Real.log ((N : ℝ) + 2) + 1) ≤
      s * Real.log s * (5 + 2 * Real.log B) := by
    calc
      _ ≤ n * (Real.log s * (5 + 2 * Real.log B)) := mul_le_mul_of_nonneg_left hlog hn
      _ ≤ s * (Real.log s * (5 + 2 * Real.log B)) :=
        mul_le_mul_of_nonneg_right hns (mul_nonneg hls.le hf)
      _ = _ := by ring
  have hden : s * Real.log s * B ^ a ≤ 2 * (N : ℝ) := by linarith
  constructor
  · apply (div_le_div_iff₀ hNp hP).mpr
    have h1 := mul_le_mul_of_nonneg_right hnum hP.le
    have h2 := mul_le_mul_of_nonneg_right hden hf
    nlinarith
  · apply (div_le_div_iff₀ (sq_pos_of_pos hNp) (by positivity :
      0 < s * Real.log s * (B ^ a) ^ 2)).mpr
    have hsquare : (s * Real.log s * B ^ a) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (2 * (N : ℝ) - s * Real.log s * B ^ a)]
    have h1 := mul_le_mul_of_nonneg_right hnum
      (show 0 ≤ s * Real.log s * (B ^ a) ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_right hsquare hf
    nlinarith

theorem range_cutoff_height {s B a d : ℝ} (hs : 8 ≤ s) (hB : 1 ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hd : 0 ≤ d) :
    let N := ⌊s * Real.log s * B ^ a⌋₊
    d * B ^ (1 - a) ≤ d * s * Real.log s * B / N := by
  dsimp only
  obtain ⟨hN1, hlo, hhi, hlog⟩ := range_cutoff_geometry hs hB ha ha1
  have hNp : (0 : ℝ) < ⌊s * Real.log s * B ^ a⌋₊ := by exact_mod_cast (show 0 < ⌊s * Real.log s * B ^ a⌋₊ by omega)
  have hsp : 0 < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hBp : 0 < B := by linarith
  have hP : 0 < B ^ a := Real.rpow_pos_of_pos hBp _
  calc
    _ = d * s * Real.log s * B / (s * Real.log s * B ^ a) := by
      rw [Real.rpow_sub hBp, Real.rpow_one]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hNp hhi

end CriticalFK.F10
