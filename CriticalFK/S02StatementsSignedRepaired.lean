import CriticalFK.S02DefsTorusContinuous
import CriticalFK.S02StatementsSigned

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open LQGMetric.SupTail
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.18-maximum input, p.26, REPAIRED continuous-function Borel coding.
The variance/increment bounds are conclusions about the actual Fourier torus
field, not premises passed to the paper theorem. from: torus Green kernel,
Gaussian realization, circle averaging. Replaces TorusCircleInput. -/
def TorusCircleInput_repaired : Prop :=
  ContinuousTorusCircleSpecification continuousTorusCircleLaw ∧
  ∃ A C : ℝ, 0 < A ∧ 0 ≤ C ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ferniqueBox 0 1,
      Var[fun X => torusCircleValue X r z; continuousTorusCircleLaw] ≤ Real.log r⁻¹ + C ∧
      ∀ w ∈ ferniqueBox 0 1, ‖z - w‖ ≤ r →
        ∫ X, (torusCircleValue X r w - torusCircleValue X r z) ^ 2
          ∂continuousTorusCircleLaw ≤ A * ‖z - w‖ / r

/-- U2.18-maximum, p.26, REPAIRED continuous-function Borel coding.
The entire spatial supremum, exact 2log(1/r) leading term, and logarithmic
correction are unchanged. from: TorusCircleInput_repaired,
MaximumFromCovariance. Replaces U2_18_maximum. -/
def U2_18_maximum_repaired : Prop :=
  ContinuousTorusCircleSpecification continuousTorusCircleLaw ∧
    ∃ K : ℝ, 0 < K ∧
      Tendsto (fun r => continuousTorusCircleLaw {X | ∃ z ∈ ferniqueBox 0 1,
        2 * Real.log r⁻¹ + K * Real.log (Real.log r⁻¹) < torusCircleValue X r z})
        (𝓝[>] 0) (𝓝 0)

end CriticalFK.S02
