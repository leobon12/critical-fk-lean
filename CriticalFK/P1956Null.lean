import CriticalFK.P1956Paths
import CriticalFK.P1923Plan
import CriticalFK.P1402Soft

/-! P1956: from small masses of keys with a hit to the null set of `P1923.Gap2`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1956
open I01 P1923

/-- Keys with a step near the cutoff, or a large step near the end, have small mass, for a suitable ε, along every sequence of scales. -/
def Small : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ (w : Fin c.firsts → ℝ) (i : ℕ), i < c.key.schema.sweeps →
  ∀ κ lam τ : ℝ, 0 < κ → 0 < lam → 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ε ≤ κ * lam ∧ ∀ P : ℕ → ℝ, (∀ j, 1 < P j) → Tendsto P atTop atTop →
    ∀ᶠ j in atTop, completedReferenceLaw c (P j) {k | lam < lin c w (keyScales c (P j) k) ∧
      Hit (P j) ε (κ * lin c w (keyScales c (P j) k)) (keyWord c k i)} ≤ ENNReal.ofReal τ

theorem Gap2_small (H : Small) : CriticalFK.P1923.Gap2 := by
  intro c hc _ P hP1 hP
  refine ⟨calm_open c, fun R₀ hR => ?_⟩
  have := hR.1
  have := hR.2.1
  let B (i : ℕ) (κ : ℚ) (n : ℕ) : Set ChartScales := ⋂ ε ∈ Ioi (0:ℝ), Loud c (centralForm c) i κ (1 / ((n : ℝ) + 1)) ε
  have hB : ∀ i < c.key.schema.sweeps, ∀ κ ∈ cutoffs c, ∀ n, R₀ (B i κ n) = 0 := by
    intro i hi κ hκ n
    have hκ0 : (0:ℝ) < κ := by exact_mod_cast hκ.1
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun τ hτ _ => ?_) zero_le
    rw [zero_add]
    have hτ' : (0:ℝ) < τ := hτ
    obtain ⟨ε, hε, hε', h1⟩ := H c hc (centralForm c) i hi κ (1 / ((n : ℝ) + 1)) τ hκ0 (by positivity) hτ'
    have hO := loud_open c (centralForm c) i κ (1 / ((n : ℝ) + 1)) ε
    refine (measure_mono (biInter_subset_of_mem (mem_Ioi.2 hε))).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal (measure_ne_top R₀ (Loud c (centralForm c) i κ (1 / ((n : ℝ) + 1)) ε))]
    refine ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    obtain ⟨j, j1, j2⟩ := ((P1402.open_mass hR hO (not_le.1 hlt)).and (h1 P hP1 hP)).exists
    rw [measureReal_def, Measure.map_apply (measurable_of_countable _) hO.measurableSet] at j1
    have h2 : completedReferenceLaw c (P j) (keyScales c (P j) ⁻¹' Loud c (centralForm c) i κ (1 / ((n : ℝ) + 1)) ε) ≤ ENNReal.ofReal τ :=
      (measure_mono fun k hk => loud_hit c _ hi hκ0 hε' (hP1 j) k hk).trans j2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal hτ'.le] at h3
    exact absurd h3 (not_le.2 j1)
  have hsub : {s | lin c (centralForm c) s ≠ 0} \ Calm c ⊆ ⋃ i ∈ Iio c.key.schema.sweeps, ⋃ κ ∈ cutoffs c, ⋃ n, B i κ n := by
    rintro s ⟨h0, h1⟩
    obtain ⟨i, hi, κ, hκ, hL, h2⟩ := not_calm h0 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hL
    exact mem_iUnion₂.2 ⟨i, hi, mem_iUnion₂.2 ⟨κ, hκ, mem_iUnion.2 ⟨n, mem_iInter₂.2 fun ε hε => h2 _ ε hε hn⟩⟩⟩
  refine measure_mono_null hsub ?_
  exact (measure_biUnion_null_iff (to_countable _)).2 fun i hi => (measure_biUnion_null_iff (to_countable _)).2 fun κ hκ =>
    measure_iUnion_null_iff.2 fun n => hB i hi κ hκ n

end CriticalFK.P1956
