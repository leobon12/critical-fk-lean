import CriticalFK.I01DefsRawBuffers

/-! The stage law retained by a decorated diagonal. Compact-open Borel map
coordinates are used, so uncountable geometric observations are not assigned
the pointwise sigma algebra. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

abbrev SphereContinuous := C(ST1.Sphere,ST1.Sphere)

/-- The complete finite map (including tapes), its forward and inverse
comparison chart, and the limiting marked surface and height. -/
abbrev RawStage := PalmSample ×
  (SphereContinuous × SphereContinuous) × (S09.SphereMarked × ℝ)

/-- Use the compact-open Borel structure explicitly for both map coordinates. -/
instance rawStageMeasurable : MeasurableSpace RawStage :=
  @Prod.instMeasurableSpace _ _ inferInstance
    (@Prod.instMeasurableSpace _ _
      (@Prod.instMeasurableSpace _ _ (borel SphereContinuous) (borel SphereContinuous))
      inferInstance)

def rawStage {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (j : ℕ) (ω : Ω) : RawStage :=
  (x.primary.finite j ω,
    ((⟨primaryCoordinate x.primary ω j,(primaryCoordinate x.primary ω j).continuous⟩,
      ⟨(primaryCoordinate x.primary ω j).symm,
        (primaryCoordinate x.primary ω j).symm.continuous⟩),
      (x.sphere ω,x.height ω)))

/-- A recoupling preserves a whole finite stage, not merely the map marginal.
It is not required to preserve the original dependence across distinct sizes. -/
def SameRawStages {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (r : ℕ → ℕ) : Prop :=
  y.primary.scale = x.primary.scale ∘ r ∧
  ∀ j, Measurable (rawStage x (r j)) ∧ Measurable (rawStage y j) ∧
    y.primary.law.map (rawStage y j) = x.primary.law.map (rawStage x (r j))

theorem rawStage_finite {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    (rawStage x j ω).1 = x.primary.finite j ω := rfl

end CriticalFK.I01
