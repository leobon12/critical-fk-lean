import CriticalFK.S12DefsFourier

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

/-- L7.8 Fourier repair, p.113. Uniform integrable low-frequency domination
and an aperiodic torus gap, for the ACTUAL two-coordinate raw kernel. Compact
characteristic convergence alone is insufficient for endpoint inversion.
from: E5.1, L5.10, Section 3 logarithmic-tail asymptotics. -/
def L7_8_fourier : Prop :=
  (∀ δ : ℝ, 0 < δ → δ < Real.pi → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ θ : ℝ × ℝ, torusFrequency θ → δ ≤ max |θ.1| |θ.2| →
      ‖rawCharacteristic θ‖ ≤ ρ) ∧
  ∀ a A α : ℝ, 0 < a → a < A → 0 < α → α < 1 →
    ∃ δ c C P₀ : ℝ, 0 < δ ∧ δ < Real.pi ∧ 0 < c ∧ 0 < C ∧
      ∀ P ≥ P₀, 1 < P → ∀ t ∈ Icc a A, ∀ θ : ℝ × ℝ,
        max |θ.1| |θ.2| ≤ δ * P →
        ‖rawCharacteristic (θ.1 / P, θ.2 / P) ^ stepCount P t‖ ≤
          C * Real.exp (-c * (Real.rpow |θ.1| α + Real.rpow |θ.2| α))

/-- L7.8 endpoint-tightness repair, p.113. Both bridge endpoints have
vanishing oscillation uniformly on positive-duration/fluid-endpoint compacts.
Reversal means reversal of iid increments conditioned on their sum; continuum
time reversal must use left limits. No finite-variance hypothesis is introduced.
from: E5.1, L5.10, L7.8-endpoints, X-LevyReversal. -/
def L7_8_tightness : Prop :=
  ∀ a A ε η : ℝ, 0 < a → a < A → 0 < ε → 0 < η →
    ∀ K : Set (ℝ × ℝ), IsCompact K →
    ∃ δ P₀ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ P ≥ P₀, 1 < P → ∀ t ∈ Icc a A, ∀ z : IntegerEndpoint,
        scaledEndpoint P z ∈ K →
        endpointBridge P t z {w | bridgeEndOscillation ε δ (scaledEndpoint P z) w} <
          ENNReal.ofReal η

end CriticalFK.S12
