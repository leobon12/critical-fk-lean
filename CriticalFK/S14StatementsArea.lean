import CriticalFK.S14DefsFields
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Convex.Strict
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace CriticalFK.S14

/-- L7.27a, p.137. A bounded continuous nonzero perturbation against a finite
full-support Borel measure gives positive analytic strictly convex total area.
Every derivative has the critical exponent 2, in particular A''=4∫g²exp(2ug)>0.
This general analytic lemma is not restricted to the cylinder.
from: L2_2, E2_5, P2_6 for its chaos application; elementary integration/calculus. -/
def L7_27a : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (g : Z → ℝ),
    Continuous g → (∃ M : ℝ, ∀ z, |g z| ≤ M) → (∃ z, g z ≠ 0) →
    (∀ U : Set Z, IsOpen U → U.Nonempty → 0 < μ U) →
    (∀ u, 0 < perturbationArea μ g u) ∧
    AnalyticOnNhd ℝ (perturbationArea μ g) univ ∧
    (∀ k : ℕ, ∀ u : ℝ,
      Integrable (fun z => (2 * g z) ^ k * Real.exp (2 * u * g z)) μ ∧
      iteratedDeriv k (perturbationArea μ g) u =
        ∫ z, (2 * g z) ^ k * Real.exp (2 * u * g z) ∂μ) ∧
    (∀ u, deriv (deriv (perturbationArea μ g)) u =
      4 * ∫ z, g z ^ 2 * Real.exp (2 * u * g z) ∂μ) ∧
    (∀ u, 0 < deriv (deriv (perturbationArea μ g)) u) ∧
    StrictConvexOn ℝ univ (perturbationArea μ g)

/-- L7.27b, p.137. The OLD normalizing constant of a nondegenerate Gaussian
coefficient has a density; paired with an INDEPENDENT refreshed coefficient it
has a two-dimensional density. No injectivity, bounded density or equivalence
on all of R² is asserted. The original hypotheses of L7.27a are repeated as
geometric/measure assumptions, never its analytic conclusion.
from: L7_27a. -/
def L7_27b : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (g : Z → ℝ),
    Continuous g → (∃ M : ℝ, ∀ z, |g z| ≤ M) → (∃ z, g z ≠ 0) →
    (∀ U : Set Z, IsOpen U → U.Nonempty → 0 < μ U) →
    ∀ (m m' : ℝ) (v v' : ℝ≥0), 0 < v → 0 < v' →
      Measurable (oldConstant μ g) ∧
      (gaussianReal m v).map (oldConstant μ g) ≪ volume ∧
      ((gaussianReal m v).prod (gaussianReal m' v')).map
        (fun p => (p.2, oldConstant μ g p.1)) ≪
          (volume : Measure ℝ).prod volume

end CriticalFK.S14
