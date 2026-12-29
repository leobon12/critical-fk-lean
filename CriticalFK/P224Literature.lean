import IGBlueprint.Lib.N30_2ActualLocalizedMean
import IGBlueprint.Lib.N22_1SupportedEnergyOpen
import IGBlueprint.Lib.N22_1CollarTransport
import InteractingSLE.GFF.LocalSets.AbsContBoundary

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
open InteractingSLE.GFF IGBlueprint.Lib.N30_2MultiplierRiesz

namespace CriticalFK.P224

/-- The weak Dirichlet cutoff adapter needed for domain change at a
shared rough boundary. Source: the Markov and cutoff argument for
Imaginary Geometry I, Proposition 3.4(ii), pp.46--48 of the library's
source specification; the application here is the main paper, p.105.
The conclusion is completed zero-boundary energy, not a claim of
pointwise continuity at irregular boundary points. -/
def CutoffMarkovEnergy : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
  ∀ (U B : Window), ZBAdmissible U → (points (U ⊓ B)).Nonempty →
  ∀ (h Z : Ω → Fld U), IsZeroBoundaryGFF U h P →
    IsMarkovDecomposition (U ⊓ B) U h Z P →
  ∀ (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ),
    tsupport ψ ⊆ points B → HasCompactSupport (fderiv ℝ ψ) →
  ∀ C : ℝ, 0 ≤ C → (∀ z, |ψ z| ≤ C) →
    ∀ᵐ ω ∂P, ∃ v : gradClosure (U ⊓ B) (zeroSpace (U ⊓ B)),
      ∀ φ : Test (U ⊓ B), ⟪testVector φ, v⟫ =
        restrictDist (U ⊓ B) (h ω - Z ω) (cutoffTest ψ hψ φ)

end CriticalFK.P224
