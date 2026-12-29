import CriticalFK.F10FourierIntegral

/-! Uniform lattice concentration at the logarithmic Cauchy scale. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace CriticalFK.F10

theorem raw_pointMass_logarithmic : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ n : ℕ, N ≤ n → ∀ y : ℤ,
      wordMass rawWeight n (fun v => partialSum v n = y) ≤
        ENNReal.ofReal (C / ((n : ℝ) * Real.log n)) := by
  obtain ⟨c, δ, hc, hd, hd4, hsmall⟩ := raw_charFun_small_decay
  obtain ⟨ρ, hr, hr1, haway⟩ := raw_charFun_away_decay hd
    (hd4.trans (by linarith [Real.two_le_pi]))
  have hdlog : 0 < c * Real.log 4 := mul_pos hc (Real.log_pos (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (exponential_remainders_eventually hdlog hr.le hr1)
  let C : ℝ := (1 / Real.pi) * (2 / c + 2 * Real.pi)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, max N 2, le_max_right _ _, ?_⟩
  intro n hn y
  obtain ⟨hn2, he, hp⟩ := hN n ((le_max_left _ _).trans hn)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hD : 0 < (n : ℝ) * Real.log n := mul_pos hnp hlog
  have hi := raw_charFun_integral_envelope hc hd hd4 hr.le hsmall haway hn2
  have hi' : (∫ t in 0..Real.pi, ‖charFun (latticeLaw rawPMF) t‖ ^ n) ≤
      2 / (c * n * Real.log n) + 2 * Real.pi / ((n : ℝ) * Real.log n) := by
    have h1 := mul_le_mul_of_nonneg_left he Real.pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left hp Real.pi_pos.le
    ring_nf at hi h1 h2 ⊢
    linarith
  have hpoint := displacement_pointMass_le_charFun_power n y
  rw [raw_charFun_integral_even] at hpoint
  have hbound : (wordMass rawWeight n (fun v => partialSum v n = y)).toReal ≤
      C / ((n : ℝ) * Real.log n) := by
    calc
      _ ≤ (1 / (2 * Real.pi)) * (2 * (2 / (c * n * Real.log n) +
          2 * Real.pi / ((n : ℝ) * Real.log n))) := hpoint.trans (by gcongr)
      _ = _ := by dsimp [C]; field_simp
  have hfinite : wordMass rawWeight n (fun v => partialSum v n = y) ≠ ⊤ :=
    ne_top_of_le_ne_top (by norm_num) (wordMass_le_one _ rawWeight_sum _ _)
  rw [← ENNReal.ofReal_toReal hfinite]
  exact ENNReal.ofReal_le_ofReal hbound

theorem comparable_log_scale {s n : ℕ} (hs : 16 ≤ s) (hn : s ≤ 4 * n) :
    (s : ℝ) * Real.log s ≤ 8 * ((n : ℝ) * Real.log n) := by
  have hs16 : (16 : ℝ) ≤ s := by exact_mod_cast hs
  have hn4 : (s : ℝ) ≤ 4 * n := by exact_mod_cast hn
  have hn4' : (4 : ℝ) ≤ n := by linarith
  have hsp : (0 : ℝ) < s := by linarith
  have hnp : (0 : ℝ) < n := by linarith
  have hsq : (s : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hl := Real.log_le_log hsp hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hl0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hn4 hl0
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ (4 : ℝ) * n by positivity)
  nlinarith

theorem raw_pointMass_chunkScale : ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 16 ≤ s₀ ∧
    ∀ s n : ℕ, s₀ ≤ s → s ≤ 4 * n → ∀ y : ℤ,
      wordMass rawWeight n (fun v => partialSum v n = y) ≤
        ENNReal.ofReal (C * (chunkScale s)⁻¹) := by
  obtain ⟨C, hC, N, hN, hbound⟩ := raw_pointMass_logarithmic
  refine ⟨16 * C / Real.pi ^ 2, by positivity, max 16 (4 * N), le_max_left _ _, ?_⟩
  intro s n hs hn y
  have hnN : N ≤ n := by omega
  have hs16 : 16 ≤ s := (le_max_left _ _).trans hs
  have hsp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hls : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  apply (hbound n hnN y).trans
  apply ENNReal.ofReal_le_ofReal
  have hcomp := comparable_log_scale hs16 hn
  have hd : 0 < (n : ℝ) * Real.log n := mul_pos hnp hln
  have hds : 0 < (s : ℝ) * Real.log s := mul_pos hsp hls
  have hratio : C / ((n : ℝ) * Real.log n) ≤ 8 * C / ((s : ℝ) * Real.log s) := by
    apply (div_le_div_iff₀ hd hds).mpr
    nlinarith
  convert! hratio using 1
  dsimp [chunkScale]
  field_simp
  ring

end CriticalFK.F10
