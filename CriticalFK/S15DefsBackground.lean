import CriticalFK.S15DefsGeometry
import CriticalFK.ST2Sobolev
import IGBlueprint.Lib.CurveBorel

noncomputable section
open Set MeasureTheory Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S15

/-- No new sphere: use ST2's sphere and the library's chordal metric, whose
induced arclength is the round line element. -/
local instance roundBackgroundMetric : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

def roundArea : Measure ST2.Sphere :=
  (volume.withDensity (fun z : ℂ => ENNReal.ofReal (ST2.ground z))).map pt

/-- Simultaneously change the line element by w and area by w². -/
def weightedEL {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (w : X → ℝ≥0∞) (Γ : Set (Curve X)) : ℝ≥0∞ :=
  ⨆ (ρ : X → ℝ≥0∞) (_ : AdmissibleDensity (A.withDensity (fun x => (w x)^2)) ρ),
    (⨅ γ ∈ Γ, lineIntegral (fun x => ρ x * w x) γ)^2 /
      energy (A.withDensity (fun x => (w x)^2)) ρ

@[simp] theorem weightedEL_one {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (A : Measure X) (Γ : Set (Curve X)) :
    weightedEL A (fun _ => 1) Γ = extremalLength A Γ := by
  simp [weightedEL, extremalLength]
end CriticalFK.S15
