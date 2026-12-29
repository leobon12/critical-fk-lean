import CriticalFK.S01DefsEstimates

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- General power bias; it is a measure before positivity and finiteness are proved. -/
def powerBias {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ℝ) (p : ℝ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (A ω ^ p) /
    ∫⁻ x, ENNReal.ofReal (A x ^ p) ∂P)

def areaHeightKernel {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Ω → ℝ) (γ p v : ℝ) : Measure (Ω × ℝ) :=
  (powerBias P A p).map (fun ω => (ω, Real.log (v / A ω) / γ))

def heightIntensity (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun m => ENNReal.ofReal (Real.exp (-2 * a * m)))
def areaIntensity (γ p : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun v => ENNReal.ofReal (v ^ (-1 - p) / γ))

def subcriticalCylinderState (γ : ℝ) (ω : ShapeSample) : ST2.State :=
  (roundCylinderScalar (ST2.QGamma γ) (cylinderField γ ω),
    ST2.probabilityVersion (((L_gamma γ ω)⁻¹ • shapeMeasure γ (drift γ) ω).map pt))

example (a m : ℝ) : Real.exp (-2 * a * m) > 0 := Real.exp_pos _
example {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (A : Ω → ℝ) (γ p v : ℝ) :
    areaHeightKernel P A γ p v =
      (powerBias P A p).map (fun ω => (ω, Real.log (v / A ω) / γ)) := rfl

end CriticalFK.S01
