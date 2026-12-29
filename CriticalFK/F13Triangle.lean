import CriticalFK.F13Common
import CriticalFK.F13Finite

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
  [Nonempty X] [Nonempty Y] [Nonempty Z]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [BorelSpace X] [BorelSpace Y] [BorelSpace Z]

/-- Gluing two ambient spaces over the common compact middle space adds
at most their costs. No equality of the three total masses is required. -/
theorem ghpEDist_le_cost_add (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
    (a : Ambient X Y) (b : Ambient Y Z) :
    ghpEDist μ κ ≤ a.cost μ ν + b.cost ν κ := by
  letI : MetricSpace (X ⊕ Y) := a.metric
  letI : TopologicalSpace (X ⊕ Y) := a.metric.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  letI : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  letI : CompactSpace (X ⊕ Y) := a.compactSpace
  letI : MetricSpace (Y ⊕ Z) := b.metric
  letI : TopologicalSpace (Y ⊕ Z) := b.metric.toUniformSpace.toTopologicalSpace
  letI : MeasurableSpace (Y ⊕ Z) := borel (Y ⊕ Z)
  letI : BorelSpace (Y ⊕ Z) := ⟨rfl⟩
  letI : CompactSpace (Y ⊕ Z) := b.compactSpace
  let G := GlueSpace a.right b.left
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let l : X ⊕ Y → G := toGlueL a.right b.left
  let r : Y ⊕ Z → G := toGlueR a.right b.left
  have hl : Isometry l := toGlueL_isometry a.right b.left
  have hr : Isometry r := toGlueR_isometry a.right b.left
  have hc : l ∘ Sum.inr = r ∘ Sum.inl := toGlue_commute a.right b.left
  have hlm := hl.continuous.measurable
  have hrm := hr.continuous.measurable
  have hH : hausdorffEDist (range (l ∘ Sum.inl)) (range (r ∘ Sum.inr)) ≤
      hausdorffEDist (range (Sum.inl : X → X ⊕ Y)) (range Sum.inr) +
      hausdorffEDist (range (Sum.inl : Y → Y ⊕ Z)) (range Sum.inr) := by
    calc
      _ ≤ hausdorffEDist (range (l ∘ Sum.inl)) (range (l ∘ Sum.inr)) +
          hausdorffEDist (range (l ∘ Sum.inr)) (range (r ∘ Sum.inr)) :=
        hausdorffEDist_triangle
      _ = _ := by
        rw [hc, ← hc, range_comp l Sum.inl, range_comp l Sum.inr,
          hausdorffEDist_image hl]
        rw [← range_comp, hc, range_comp r Sum.inl, range_comp r Sum.inr,
          hausdorffEDist_image hr]
  have hP : levyProkhorovEDist (μ.map (l ∘ Sum.inl)) (κ.map (r ∘ Sum.inr)) ≤
      levyProkhorovEDist (μ.map Sum.inl) (ν.map (Sum.inr : Y → X ⊕ Y)) +
      levyProkhorovEDist (ν.map (Sum.inl : Y → Y ⊕ Z)) (κ.map Sum.inr) := by
    calc
      _ ≤ levyProkhorovEDist (μ.map (l ∘ Sum.inl)) (ν.map (l ∘ Sum.inr)) +
          levyProkhorovEDist (ν.map (l ∘ Sum.inr)) (κ.map (r ∘ Sum.inr)) :=
        levyProkhorovEDist_triangle _ _ _
      _ = _ := by
        conv_lhs => arg 2; rw [hc]
        rw [← Measure.map_map hlm a.left.continuous.measurable,
          ← Measure.map_map hlm a.right.continuous.measurable,
          ← Measure.map_map hrm b.left.continuous.measurable,
          ← Measure.map_map hrm b.right.continuous.measurable,
          prokhorov_map_isometry hl, prokhorov_map_isometry hr]
  apply (ghpEDist_le_common μ κ (hl.comp a.left) (hr.comp b.right)).trans
  exact max_le (hH.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    (hP.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

/-- Exact triangle inequality for compact spaces with arbitrary finite measures. -/
theorem ghpEDist_triangle (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure κ] :
    ghpEDist μ κ ≤ ghpEDist μ ν + ghpEDist ν κ := by
  change ghpEDist μ κ ≤ (⨅ a : Ambient X Y, a.cost μ ν) +
    (⨅ b : Ambient Y Z, b.cost ν κ)
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro a
  rw [ENNReal.add_iInf]
  exact le_iInf fun b => ghpEDist_le_cost_add μ ν κ a b

end CriticalFK.F13
