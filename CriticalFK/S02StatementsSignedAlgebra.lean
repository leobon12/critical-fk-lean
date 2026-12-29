import CriticalFK.S02DefsSigned
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- L2.18 measure-algebra bridge, p.26: arbitrary integrable signed densities
have the claimed negative and variation measures. This remains general in the
measure and density, rather than specializing an elementary fact to GFFs.
from: Jordan decomposition uniqueness, positive/negative density decomposition. -/
def DensityJordanParts : Prop :=
  ∀ {E : Type} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ), Integrable f μ →
    (SignedMeasure.toJordanDecomposition (μ.withDensityᵥ f)).negPart =
      μ.withDensity (fun x => ENNReal.ofReal (-f x)) ∧
    SignedMeasure.totalVariation (μ.withDensityᵥ f) = μ.withDensity (fun x => ENNReal.ofReal |f x|)

/-- L2.18 literal signed-measure interpretation, p.26: the density-based
negativeApprox/variationApprox are the Jordan parts of signedApprox on K once
integrability is proved. Nothing about the definition's nonintegrable fallback
is used as a convergence theorem. from: DensityJordanParts, restriction of
withDensity; L2_18_integrability in the random-field application. -/
def SignedApproximationParts : Prop :=
  ∀ (U : Window) (h : Fld U) (ε : ℝ) (K : Set ℂ), MeasurableSet K →
    Integrable (signedDensity h ε) (volume.restrict K) →
    (signedApprox h ε K).toJordanDecomposition.negPart = (negativeApprox h ε).restrict K ∧
    (signedApprox h ε K).totalVariation = (variationApprox h ε).restrict K

end CriticalFK.S02
