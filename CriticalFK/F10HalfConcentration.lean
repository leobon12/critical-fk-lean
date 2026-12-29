import CriticalFK.F10LocalConcentration

/-! The endpoint estimate for both halves of a typical chunk. -/
noncomputable section
open scoped ENNReal
namespace CriticalFK.F10

theorem comparable_log_scale_sixteen {s n : ℕ} (hs : 256 ≤ s) (hn : s ≤ 16 * n) :
    (s : ℝ) * Real.log s ≤ 32 * ((n : ℝ) * Real.log n) := by
  have hs256 : (256 : ℝ) ≤ s := by exact_mod_cast hs
  have hn16 : (s : ℝ) ≤ 16 * n := by exact_mod_cast hn
  have hn16' : (16 : ℝ) ≤ n := by linarith
  have hsp : (0 : ℝ) < s := by linarith
  have hnp : (0 : ℝ) < n := by linarith
  have hsq : (s : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hl := Real.log_le_log hsp hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hl0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hn16 hl0
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (16 : ℝ) * n by positivity)
  nlinarith

theorem raw_pointMass_chunkScale_sixteen : ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 256 ≤ s₀ ∧
    ∀ s n : ℕ, s₀ ≤ s → s ≤ 16 * n → ∀ y : ℤ,
      wordMass rawWeight n (fun v => partialSum v n = y) ≤
        ENNReal.ofReal (C * (chunkScale s)⁻¹) := by
  obtain ⟨C, hC, N, hN, hb⟩ := raw_pointMass_logarithmic
  refine ⟨64 * C / Real.pi ^ 2, by positivity, max 256 (16 * N), le_max_left _ _, ?_⟩
  intro s n hs hn y
  have hnN : N ≤ n := by omega
  have hs256 : 256 ≤ s := (le_max_left _ _).trans hs
  have hsp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hls : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply (hb n hnN y).trans
  apply ENNReal.ofReal_le_ofReal
  have hcomp := comparable_log_scale_sixteen hs256 hn
  have hd : 0 < (n : ℝ) * Real.log n := mul_pos hnp hln
  have hds : 0 < (s : ℝ) * Real.log s := mul_pos hsp hls
  have hratio : C / ((n : ℝ) * Real.log n) ≤ 32 * C / ((s : ℝ) * Real.log s) := by
    apply (div_le_div_iff₀ hd hds).mpr
    nlinarith
  convert! hratio using 1
  dsimp [chunkScale]
  field_simp
  ring

theorem half_counts_typical {s n : ℕ} (hs : 16 ≤ s) (hn : s ≤ 4 * n) :
    s ≤ 16 * (n / 2) ∧ s ≤ 16 * (n - n / 2) := by omega

end CriticalFK.F10
