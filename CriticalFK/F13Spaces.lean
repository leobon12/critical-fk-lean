import CriticalFK.F13Definitions

/-! Compact metric spaces with finite Borel measures, modulo
measure-preserving isometry. The carrier, not just the measure's support,
is retained. Thus zero measures and isolated zero-mass points are allowed.
-/

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

universe u

/-- Nonempty compact metric spaces with finite Borel measures. -/
structure CompactMM where
  Carrier : Type u
  metric : MetricSpace Carrier
  compact : @CompactSpace Carrier metric.toUniformSpace.toTopologicalSpace
  nonempty : Nonempty Carrier
  measure : @Measure Carrier (@borel Carrier metric.toUniformSpace.toTopologicalSpace)
  finite : @IsFiniteMeasure Carrier (@borel Carrier metric.toUniformSpace.toTopologicalSpace) measure

instance : CoeSort CompactMM (Type u) := ⟨CompactMM.Carrier⟩
instance (X : CompactMM) : MetricSpace X := X.metric
instance (X : CompactMM) : CompactSpace X := X.compact
instance (X : CompactMM) : Nonempty X := X.nonempty
instance (X : CompactMM) : MeasurableSpace X := borel X
instance (X : CompactMM) : BorelSpace X := ⟨rfl⟩
instance (X : CompactMM) : IsFiniteMeasure X.measure := X.finite

/-- Equivalence of whole metric-measure spaces, not merely their supports. -/
def MeasureIsometry (X Y : CompactMM) : Prop :=
  ∃ f : X ≃ᵢ Y, X.measure.map f = Y.measure

theorem measureIsometry_refl (X : CompactMM) : MeasureIsometry X X := by
  refine ⟨IsometryEquiv.refl X, ?_⟩
  exact Measure.map_id

theorem measureIsometry_symm {X Y : CompactMM} (h : MeasureIsometry X Y) :
    MeasureIsometry Y X := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.symm, ?_⟩
  rw [← hf, Measure.map_map f.symm.continuous.measurable f.continuous.measurable]
  have heq : (f.symm : Y → X) ∘ f = id := by funext x; exact f.symm_apply_apply x
  rw [heq, Measure.map_id]

theorem measureIsometry_trans {X Y Z : CompactMM}
    (h : MeasureIsometry X Y) (k : MeasureIsometry Y Z) : MeasureIsometry X Z := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨f.trans g, ?_⟩
  change X.measure.map (g ∘ f) = Z.measure
  rw [← Measure.map_map g.continuous.measurable f.continuous.measurable, hf, hg]

instance compactMMSetoid : Setoid CompactMM where
  r := MeasureIsometry
  iseqv := ⟨measureIsometry_refl, measureIsometry_symm, measureIsometry_trans⟩

/-- The intended GHP space of nonempty compact finite-measure spaces.
The metric existence theorem is recorded separately in `F13Statement`. -/
def GHPspace := Quotient compactMMSetoid

def toGHPspace (X : CompactMM) : GHPspace := Quotient.mk' X

/-- A compiled zero-mass witness for the bundled definition. -/
noncomputable def zeroPoint : CompactMM where
  Carrier := Unit
  metric := inferInstance
  compact := inferInstance
  nonempty := inferInstance
  measure := 0
  finite := inferInstance

/-- A compiled probability witness for the bundled definition. -/
noncomputable def probabilityPoint : CompactMM where
  Carrier := Unit
  metric := inferInstance
  compact := inferInstance
  nonempty := inferInstance
  measure := @Measure.dirac Unit (borel Unit) ()
  finite := inferInstance

end CriticalFK.F13
