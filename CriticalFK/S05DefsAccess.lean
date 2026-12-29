import CriticalFK.S05DefsBoundary

/-! Fresh-contact accesses use collars whose width may shrink at the pinch.
A uniform positive collar width at the pinch is not part of the paper. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

def clampedUnit (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), by constructor <;> simp⟩

def contactCollar (H : FreshBoundaryContact) (U : Set ℂ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo 0 1 ∧ z.2 ∈ Ioo 0 1 ∧
    1 - z.2 < Metric.infDist (H.arc (clampedUnit z.1))
      (H.trace '' Icc 0 H.contact) / 2 ∧
    (z.2 : ℂ) * H.arc (clampedUnit z.1) ∈ U}

def freshAccess (H : FreshBoundaryContact) (U : Set ℂ)
    (f : ℂ → ℂ) (p : ℂ) : Prop :=
  p ∈ S04.boundaryCircle ∧
  Tendsto (fun z : ℝ × ℝ => inverseChart f ((z.2 : ℂ) * H.arc (clampedUnit z.1)))
    (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))) (𝓝 p)

example : (clampedUnit 0).val = 0 := by simp [clampedUnit]
example : (clampedUnit 1).val = 1 := by simp [clampedUnit]

end CriticalFK.S05
