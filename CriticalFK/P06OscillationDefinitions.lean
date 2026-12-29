import HigherDimLFPP.TwoD.CoupledGFF
import CriticalFK.P06Definitions

/-! Boundary semicircle averages of the Neumann field have the law of
`sqrt 2` times the circle averages of the unit-circle-pinned whole-plane
field, at real centers. Coordinates are scaled by the reference radius. -/
noncomputable section
open MeasureTheory PositiveQMetric

namespace CriticalFK.P06

def circleEndpointTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : WhiteNoiseIndex 2 → Ω → ℝ) (κ : HigherDimLFPP.Rd 2 → ℝ) (r x : ℝ) :
    Measure Ω :=
  let v := Real.sqrt 2 • HigherDimLFPP.circVec κ r (x : ℂ)
  P.withDensity (fun ω => ENNReal.ofReal (Real.exp (W v ω - ‖v‖ ^ 2 / 2)))

/-- The event that the oscillation within distance `A*r` exceeds `t`.
The parameter `u` ranges over the closed real interval `[-A,A]`. -/
def semicircleOscillationEvent {Ω : Type*} (Y : ℂ → Ω → ℝ) (r x A t : ℝ) : Set Ω :=
  {ω | ∃ u : ℝ, |u| ≤ A ∧
    t < |Real.sqrt 2 * (Y ((x : ℂ) + (r : ℂ) * (u : ℂ)) ω - Y (x : ℂ) ω)|}

end CriticalFK.P06
