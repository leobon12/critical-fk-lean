import CriticalFK.F13Perturbation
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- Rounding each atom upwards by at most `δ` changes Prokhorov distance
by at most the number of atoms times `δ`. -/
theorem prokhorov_le_card_mul {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X] (μ ν : Measure X) {δ : ℝ≥0∞}
    (h : ∀ x, μ {x} ≤ ν {x} ∧ ν {x} ≤ μ {x} + δ) :
    levyProkhorovEDist μ ν ≤ Fintype.card X * δ := by
  classical
  apply prokhorov_le_of_set_bound
  intro s hs
  have hμ := μ.tsum_indicator_apply_singleton s hs
  have hν := ν.tsum_indicator_apply_singleton s hs
  rw [tsum_fintype] at hμ hν
  rw [← hμ, ← hν]
  constructor
  · apply le_add_of_le_left
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ s <;> simp [Set.indicator_apply, hx, (h x).1]
  · calc
      _ ≤ ∑ x : X, (s.indicator (fun x => μ {x}) x + δ) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ s <;> simp [Set.indicator_apply, hx, (h x).2]
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

end CriticalFK.F13
