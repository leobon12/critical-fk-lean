import CriticalFK.S15DefsExtremal
import CriticalFK.ST1Geometry

/-! The raw conformal background is a DERIVED measure on ST1's existing flag
surface. It must never be replaced by ST1.area with the line element unchanged. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S15

/-- Actual Euclidean area of all equilateral flags, with no triangle or sphere
probability normalization. Boundary identifications have zero area. -/
def flagBackgroundArea {n : ℕ+} (σ : ST1.Rotation n) : Measure (ST1.FlagSphere σ) :=
  ∑ t : ST1.Flag n,
    ((volume : Measure ℂ).comap ST1.triangleCoordinate).map (ST1.flagInclusion σ t)

example {n : ℕ+} (σ : ST1.Rotation n) : flagBackgroundArea σ =
    ∑ t : ST1.Flag n,
      ((volume : Measure ℂ).comap ST1.triangleCoordinate).map (ST1.flagInclusion σ t) := rfl
end CriticalFK.S15
