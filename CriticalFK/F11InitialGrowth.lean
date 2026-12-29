import CriticalFK.F11Probability
import CriticalFK.F11Growth

namespace CriticalFK.F11

open Filter MeasureTheory
open scoped Topology ENNReal

theorem initial_growth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (A : ℕ → ℝ) {ξ : ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hq : ∀ᶠ j in atTop, p ≤ μ {ω | X j ω ≤ 2 * A j})
    (escape : ∀ σ : ℝ, 0 < σ → σ < ξ → ∀ M : ℝ,
      Tendsto (fun j => μ {ω | X j ω ≤ M * (2 : ℝ) ^ (σ * (j : ℝ))})
        atTop (𝓝 0)) :
    LowerGrowth A ξ := by
  intro σ hσ hσξ
  have ht := quantile_growth μ X A (fun j => (2 : ℝ) ^ (σ * (j : ℝ)))
    hp (fun j => Real.rpow_pos_of_pos (by norm_num) _) hq (escape σ hσ hσξ)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨1, zero_lt_one, J, ?_⟩
  intro j hj
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp (hJ j hj)

theorem initial_growth_ennreal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ≥0∞) (A : ℕ → ℝ) {ξ : ℝ} {p : ℝ≥0∞}
    (hp : 0 < p) (hq : ∀ᶠ j in atTop, p ≤ μ {ω | X j ω ≤ ENNReal.ofReal (2 * A j)})
    (escape : ∀ σ : ℝ, 0 < σ → σ < ξ → ∀ M : ℝ,
      Tendsto (fun j => μ {ω | X j ω ≤ ENNReal.ofReal (M * (2 : ℝ) ^ (σ * (j : ℝ)))})
        atTop (𝓝 0)) :
    LowerGrowth A ξ := by
  intro σ hσ hσξ
  have ht := quantile_growth_ennreal μ X A (fun j => (2 : ℝ) ^ (σ * (j : ℝ)))
    hp (fun j => Real.rpow_pos_of_pos (by norm_num) _) hq (escape σ hσ hσξ)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨1, zero_lt_one, J, ?_⟩
  intro j hj
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp (hJ j hj)

theorem preceding_threshold {ξ δ : ℝ} {s j i : ℕ} (hi : s + i ≤ j) :
    (2 : ℝ) ^ ((ξ - δ) * ((j - i - s : ℕ) : ℝ)) /
        (2 : ℝ) ^ ((ξ - δ) * ((j - s : ℕ) : ℝ)) =
      shellWeight ξ i * (2 : ℝ) ^ (δ * (i : ℝ)) := by
  rw [← Real.rpow_sub (by norm_num), shellWeight, ← Real.rpow_add (by norm_num)]
  rw [Nat.cast_sub (show s ≤ j - i by omega), Nat.cast_sub (show i ≤ j by omega),
    Nat.cast_sub (show s ≤ j by omega)]
  congr 1
  ring

theorem barrier_amplification {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ => (2 : ℝ) ^ (δ * (N : ℝ))) atTop atTop :=
  (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop)

#print axioms initial_growth
#print axioms initial_growth_ennreal
#print axioms preceding_threshold
#print axioms barrier_amplification

end CriticalFK.F11
