import CriticalFK.F13Definitions
import GMCTilings.Limit.Levy

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

/-- Prokhorov distance is unchanged by embedding a compact space isometrically
in another metric space. Both measures retain their entire mass. -/
theorem prokhorov_map_isometry {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [CompactSpace X] [MeasurableSpace X] [MeasurableSpace Z]
    [BorelSpace X] [BorelSpace Z] {f : X → Z} (hf : Isometry f)
    (μ ν : Measure X) :
    levyProkhorovEDist (μ.map f) (ν.map f) = levyProkhorovEDist μ ν := by
  have hm := hf.continuous.measurable
  apply le_antisymm
  · exact GMCTilings.Limit.levyProkhorovEDist_map_le_of_lipschitz hm
      (fun x y => (hf x y).le) μ ν
  · apply levyProkhorovEDist_le_of_forall
    intro ε B hε ht hB
    have himage := hf.isClosedEmbedding.measurableEmbedding.measurableSet_image' hB
    have hthick : f ⁻¹' thickening ε.toReal (f '' B) = thickening ε.toReal B := by
      ext x
      simp only [mem_preimage, mem_thickening_iff]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hxy⟩
        exact ⟨y, hy, by simpa only [hf.dist_eq] using hxy⟩
      · rintro ⟨y, hy, hxy⟩
        exact ⟨f y, ⟨y, hy, rfl⟩, by simpa only [hf.dist_eq] using hxy⟩
    have hl := left_measure_le_of_levyProkhorovEDist_lt hε himage
    have hr := right_measure_le_of_levyProkhorovEDist_lt hε himage
    rw [Measure.map_apply hm himage, hf.injective.preimage_image,
      Measure.map_apply hm isOpen_thickening.measurableSet, hthick] at hl hr
    exact ⟨hl, hr⟩

/-- Elementary comparison of the paper's sum product distance with Mathlib's
maximum product distance. The two Hausdorff convergence assertions agree. -/
theorem graph_product_metrics {S : Type*} [MetricSpace S]
    (p q : (S × S) × ℝ) :
    dist p q ≤ dist p.1.1 q.1.1 + dist p.1.2 q.1.2 + |p.2 - q.2| ∧
    dist p.1.1 q.1.1 + dist p.1.2 q.1.2 + |p.2 - q.2| ≤ 3 * dist p q := by
  have h₁ := dist_nonneg (x := p.1.1) (y := q.1.1)
  have h₂ := dist_nonneg (x := p.1.2) (y := q.1.2)
  have h₃ := abs_nonneg (p.2 - q.2)
  change max (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) |p.2 - q.2| ≤ _ ∧ _ ≤
    3 * max (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) |p.2 - q.2|
  constructor
  · apply max_le
    · apply max_le <;> linarith
    · linarith
  · have h₄ := (le_max_left (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)).trans
      (le_max_left (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) |p.2 - q.2|)
    have h₅ := (le_max_right (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)).trans
      (le_max_left (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) |p.2 - q.2|)
    have h₆ := le_max_right (max (dist p.1.1 q.1.1) (dist p.1.2 q.1.2)) |p.2 - q.2|
    linarith

end CriticalFK.F13
