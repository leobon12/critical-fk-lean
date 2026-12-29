import CriticalFK.F04InteriorCutoffs

/-! # Uniform eventual agreement on each interior box. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

theorem eventually_contains_box {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Icc δ R ×ˢ Icc δ R ⊆ coreBox n := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R (1 / δ))
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hR : R ≤ (n : ℝ) + 2 := by linarith [le_max_left R (1 / δ)]
  have hI : 1 / δ ≤ (n : ℝ) + 2 := by linarith [le_max_right R (1 / δ)]
  have hlo : 1 / ((n : ℝ) + 2) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (div_le_iff₀ hδ).mp hI
    nlinarith
  rintro z ⟨hx, hy⟩
  exact ⟨⟨hlo.trans hx.1, hx.2.trans hR⟩, ⟨hlo.trans hy.1, hy.2.trans hR⟩⟩

theorem eventually_powerApprox_eq_on_box (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, EqOn (powerApprox k n) (killedPower k) (Icc δ R ×ˢ Icc δ R) := by
  filter_upwards [eventually_contains_box hδ R] with n hn
  exact fun z hz => powerApprox_eq_on_core k n (hn hz)

theorem eventually_powerApprox_eq (k : ℕ) (z : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, powerApprox k n z = killedPower k z := by
  by_cases hz : z ∈ positiveQuadrant
  · have hp : 0 < min z.1 z.2 := lt_min hz.1 hz.2
    filter_upwards [eventually_contains_box hp (max z.1 z.2)] with n hn
    exact powerApprox_eq_on_core k n (hn
      ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩)
  · exact Eventually.of_forall fun n => by simp [powerApprox, killedPower, hz]

theorem tendsto_powerApprox (k : ℕ) (z : ℝ × ℝ) :
    Tendsto (fun n => powerApprox k n z) atTop (𝓝 (killedPower k z)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_powerApprox_eq k z] with n hn
  exact hn.symm

#print axioms eventually_powerApprox_eq_on_box
#print axioms tendsto_powerApprox

end CriticalFK.F04.Localization
