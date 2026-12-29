import CriticalFK.S06DefsImages
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06

/-- Deterministic missing Whitney-network lemma, pp.49–51. The countable
finite-prefix majorant controls actual compatible paths, by forced intersections,
finite truncation and approximation from one side at mesh discontinuities.
This is general in the metric and the boundary measure: only a pseudo-distance on the
box is asked, because the users apply it to distances which are intrinsic in the half
plane (`modelProxy`) or in the strip (`lateralProxy`), not in the box.
from: planar separation; no stochastic disk estimate is a hypothesis. -/
def U4_10_network : Prop :=
  ∀ γ ∈ Ioc gamma0 (2 : ℝ), ∀ θ ∈ Ioo (0 : ℝ) 1,
    ∀ (D : ℂ → ℂ → ℝ≥0∞) (m : Measure ℝ), PseudoMetricOn coarseBox D →
      m (Ioo (-1 : ℝ) 3) < ⊤ →
      (∀ a b : ℝ, -2 < a → a < b → b < 3 → 0 < m (Ioo a b)) →
      slabMajorant γ θ D m < ⊤ →
      SlabAccess γ θ D m (slabMajorant γ θ D m)

/-- Generic diffuse-measure modulus used in §4.7. Weak convergence must be on
the compact boundary, including the strip ends. from: compactness and portmanteau. -/
def U4_7_measure_modulus : Prop :=
  ∀ {E : Type} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E),
    Tendsto μ atTop (𝓝 ν) → (∀ x : E, (ν : Measure E) {x} = 0) →
      ∀ ε > 0, ∃ r > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x : E,
        (μ n : Measure E) (Metric.closedBall x r) < ENNReal.ofReal ε

/-- Generic analytic boundary-to-interior modulus, §4.7. Bounded holomorphic
maps alone are insufficient (z^n); the boundary modulus is explicit.
from: Poisson formula and interior Cauchy estimates. -/
def U4_7_analytic_modulus : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∃ r > 0, ∀ F : ℂ → ℂ,
    DifferentiableOn ℂ F (Metric.ball 0 1) → ContinuousOn F (Metric.closedBall 0 1) →
    MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) →
    (∀ u ∈ Metric.sphere (0 : ℂ) 1, ∀ v ∈ Metric.sphere (0 : ℂ) 1,
      dist u v ≤ δ → dist (F u) (F v) ≤ ε / 4) →
    ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
      dist u v ≤ r → dist (F u) (F v) ≤ ε
end CriticalFK.S06
