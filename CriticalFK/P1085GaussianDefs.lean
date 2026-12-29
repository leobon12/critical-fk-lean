import CriticalFK.P1085Defs
import CriticalFK.P206GaussianBoundary

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1085
open S10 P205 Lib.N79_1Cmn

/-- A fixed chart and mean, but one full-measure event for all rotations
and all smooth angular tests. The mean is subtracted before the limit. -/
def GaussianSleeveRegularity : Prop :=
  ∀ (U : Window) (d : ℂ → ℂ), Chart U d →
    ∀ c : ℂ → ℝ, LocallyIntegrableOn c (points U) →
    ∀ᵐ h ∂gffLaw U c, ∀ (θ : ℝ) (ψ : ℝ → ℝ), AngularTest ψ →
      Tendsto (fun k =>
        h (asTest U (pull U d (fun z => sleeveDensity k ψ (cis (-θ) * z)))) -
        ∫ z, c z * pull U d (fun w => sleeveDensity k ψ (cis (-θ) * w)) z)
        atTop (𝓝 0)

end CriticalFK.P1085
