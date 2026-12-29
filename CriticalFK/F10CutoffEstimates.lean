import CriticalFK.F10CutoffRatios

/-! Uniform powers in the range parameter, with a logarithmic lattice cutoff. -/
noncomputable section
namespace CriticalFK.F10

theorem range_cutoff_drift_bound {s n B a A : ℝ} (hs : 8 ≤ s) (hn : 0 ≤ n)
    (hns : n ≤ s) (hB : 1 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1) (hA : 0 ≤ A) :
    let N := ⌊s * Real.log s * B ^ a⌋₊
    n * (A * Real.log ((N : ℝ) + 2) / N) ≤ 2 * A * (5 + 2 / a) := by
  dsimp only
  let N := ⌊s * Real.log s * B ^ a⌋₊
  have h1 := (range_cutoff_ratios hs hn hns hB ha ha1).1
  have h2 := logarithmic_power_bound hB ha
  have hNp : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N from (range_cutoff_geometry hs hB ha ha1).1)
  have hP : 0 < B ^ a := Real.rpow_pos_of_pos (by linarith) _
  calc
    _ ≤ A * (n * (Real.log ((N : ℝ) + 2) + 1) / N) := by
      calc
        _ = (n * A) * Real.log ((N : ℝ) + 2) / N := by ring
        _ ≤ (n * A) * (Real.log ((N : ℝ) + 2) + 1) / N := by
          apply div_le_div_of_nonneg_right _ hNp.le
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hA)
        _ = _ := by ring
    _ ≤ A * (2 * (5 + 2 * Real.log B) / B ^ a) := mul_le_mul_of_nonneg_left h1 hA
    _ ≤ A * (2 * ((5 + 2 / a) * B ^ a) / B ^ a) := by gcongr
    _ = _ := by field_simp

theorem range_cutoff_tail_bound {s n B a p C : ℝ} (hs : 8 ≤ s) (hn : 0 ≤ n)
    (hns : n ≤ s) (hB : 1 ≤ B) (ha : 0 < a) (ha1 : a ≤ 1)
    (hp : p < 2 * a) (hC : 0 ≤ C) :
    let N := ⌊s * Real.log s * B ^ a⌋₊
    n * (C * (Real.log ((N : ℝ) + 2) + 1) / (N : ℝ) ^ 2) ≤
      (4 * C * (5 + 2 / (2 * a - p))) / (s * Real.log s) * B ^ (-p) := by
  dsimp only
  let N := ⌊s * Real.log s * B ^ a⌋₊
  have h1 := (range_cutoff_ratios hs hn hns hB ha ha1).2
  have h2 := logarithmic_power_bound hB (show 0 < 2 * a - p by linarith)
  have hsp : 0 < s := by linarith
  have hls : 0 < Real.log s := Real.log_pos (by linarith)
  have hBp : 0 < B := by linarith
  have hP : 0 < B ^ a := Real.rpow_pos_of_pos hBp _
  calc
    _ = C * (n * (Real.log ((N : ℝ) + 2) + 1) / (N : ℝ) ^ 2) := by ring
    _ ≤ C * (4 * (5 + 2 * Real.log B) / (s * Real.log s * (B ^ a) ^ 2)) :=
      mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C * (4 * ((5 + 2 / (2 * a - p)) * B ^ (2 * a - p)) /
        (s * Real.log s * (B ^ a) ^ 2)) := by gcongr
    _ = _ := by
      rw [Real.rpow_sub hBp, show 2 * a = a * 2 by ring,
        Real.rpow_mul hBp.le, Real.rpow_two, Real.rpow_neg hBp.le]
      field_simp

theorem range_cutoff_exponential_bound {a p A d : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hp : 0 < p) (hA : 0 ≤ A) (hd : 0 < d) :
    ∃ J : ℝ, 0 < J ∧ ∀ s n B : ℝ, 8 ≤ s → 0 ≤ n → n ≤ s → 1 ≤ B →
      let N := ⌊s * Real.log s * B ^ a⌋₊
      Real.exp (n * (A * Real.log ((N : ℝ) + 2) / N) -
        d * s * Real.log s * B / N) ≤ J * B ^ (-p) := by
  obtain ⟨J, hJ, hj⟩ := exponential_power_bound hd (show 0 < 1 - a by linarith) hp
  refine ⟨Real.exp (2 * A * (5 + 2 / a)) * J, mul_pos (Real.exp_pos _) hJ, ?_⟩
  intro s n B hs hn hns hB
  dsimp only
  have h1 := range_cutoff_drift_bound hs hn hns hB ha ha1.le hA
  have h2 := range_cutoff_height hs hB ha ha1.le hd.le
  calc
    _ ≤ Real.exp (2 * A * (5 + 2 / a) - d * B ^ (1 - a)) :=
      Real.exp_le_exp.mpr (sub_le_sub h1 h2)
    _ = Real.exp (2 * A * (5 + 2 / a)) * Real.exp (-d * B ^ (1 - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (2 * A * (5 + 2 / a)) * (J * B ^ (-p)) :=
      mul_le_mul_of_nonneg_left (hj B hB) (Real.exp_pos _).le
    _ = _ := by ring

end CriticalFK.F10
