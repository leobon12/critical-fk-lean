import CriticalFK.F10RangePower

/-! Lemma 11.8, with the exact range-bin and product statement types. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem point_mass_range_bin_bound (beta : ℝ) (hbeta : 0 < beta)
    (hbeta_one : beta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 8 ≤ s₀ ∧
      ∀ s n : ℕ, s₀ ≤ s → s ≤ 4 * n → 4 * n ≤ 3 * s →
      ∀ (y : ℤ) (k : ℕ), chunkMass s n y k ≤
        ENNReal.ofReal (C * (chunkScale s)⁻¹ * ((2 : ℝ) ^ k) ^ (-1 - beta)) := by
  obtain ⟨R, hR, sr, hsr, hrange⟩ := raw_pointMass_range_power (1 + beta) (by linarith) (by linarith)
  obtain ⟨D, hD, sd, hsd, hdensity⟩ := raw_pointMass_chunkScale
  refine ⟨D + R, by positivity, max sr sd, ?_, ?_⟩
  · exact (show 8 ≤ sr by omega).trans (le_max_left _ _)
  intro s n hs hsn hns y k
  have hrs : sr ≤ s := (le_max_left _ _).trans hs
  have hds : sd ≤ s := (le_max_right _ _).trans hs
  have hsp : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hls : 0 < Real.log s := Real.log_pos (by exact_mod_cast (show 1 < s by omega))
  have hscale : 0 < chunkScale s := by dsimp [chunkScale]; positivity
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero, Real.one_rpow, mul_one]
    calc
      _ ≤ wordMass rawWeight n (fun v => partialSum v n = y) :=
        wordMass_mono _ _ _ _ (fun v h => h.1)
      _ ≤ ENNReal.ofReal (D * (chunkScale s)⁻¹) := hdensity s n hds hsn y
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hb : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hr := hrange s n hrs hsn hns y ((2 : ℝ) ^ k) hb
    rw [show -(1 + beta) = -1 - beta by ring] at hr
    calc
      _ ≤ wordMass rawWeight n (fun v => partialSum v n = y ∧
          (2 : ℝ) ^ k * chunkScale s / 2 < oscillation v) :=
        wordMass_mono _ _ _ _ (fun v h => ⟨h.1, h.2.2.resolve_left hk⟩)
      _ ≤ _ := hr
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))

theorem point_mass_range_bins_bound (beta : ℝ) (hbeta : 0 < beta)
    (hbeta_one : beta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ s₀ : ℕ, 8 ≤ s₀ ∧
      ∀ (d : ℕ) (s n : Fin d → ℕ),
      (∀ i, s₀ ≤ s i) → (∀ i, s i ≤ 4 * n i ∧ 4 * n i ≤ 3 * s i) →
      ∀ (y : Fin d → ℤ) (k : Fin d → ℕ),
        columnsMass s n y k ≤ ∏ i, ENNReal.ofReal
          (C * (chunkScale (s i))⁻¹ * ((2 : ℝ) ^ (k i)) ^ (-1 - beta)) := by
  obtain ⟨C, hC, s₀, hs₀, hb⟩ := point_mass_range_bin_bound beta hbeta hbeta_one
  refine ⟨C, hC, s₀, hs₀, ?_⟩
  intro d s n hs hn y k
  apply columnsMass_le_prod s n y k
  intro i
  exact hb (s i) (n i) (hs i) (hn i).1 (hn i).2 (y i) (k i)

end CriticalFK.F10
