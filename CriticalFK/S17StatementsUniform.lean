import CriticalFK.S17DefsExtraction

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- U9.uniform quantitative part, p.159: truncate one finite tag for the ENTIRE
countable vector. The probability bound is η+δ⁻¹q_i, simultaneously in i; it
does not assert simultaneous success at all labels. from: T7.24, C7.25, P8.1. -/
def U9_uniform_atoms : Prop :=
  ∀ (Ω Y : Type) [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (c : S14.AtomCatalogue Ω (ℕ → Y)),
    IsProbabilityMeasure μ → c.IsMeasurable → (∀ᵐ ω ∂μ, c.ValidAt ω) →
    ∀ (bad : ℤ → Ω → (ℕ → Y) → Prop),
    (∀ i a, MeasurableSet {ω | bad i ω (c.value ω a)}) →
    ∀ η : ℝ≥0∞, 0 < η → η < ∞ →
    ∃ (M : ℕ) (δ : ℝ≥0∞), 0 < δ ∧ δ < ∞ ∧
      μ (c.truncationBad M δ) ≤ η ∧
      ∀ i : ℤ, μ {ω | ∃ a < c.count ω, bad i ω (c.value ω a)} ≤
        η + δ⁻¹ * ∫⁻ ω, ∑ a ∈ Finset.range (c.count ω),
          c.weight ω a * (if bad i ω (c.value ω a) then 1 else 0) ∂μ

/-- U9.uniform selection part. The index type may include every extraction and
every integer offset. `works e q` is the specialized upstream P8.1 cover estimate
with failure q. Its countable-vector premise is what T7.24 plus the preceding
atomic estimate supply; separate finite supports for e do NOT supply it.
from: U9_uniform_atoms, T7.24, C7.25, P8.1. -/
def U9_uniform_tolerance : Prop :=
  ∀ (I : Type) (works : I → ℝ → Prop) (θ : ℝ), 0 < θ →
    (∀ f : ℕ → I, ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, ∀ q : ℝ, 0 < q → q < δ * θ → works (f n) q) →
    ∃ q : ℝ, 0 < q ∧ ∀ i : I, works i q

/-- U9.uniform, p.159: finite joint-vector estimate and the uniform contrary-
extraction selection argument. from: U9_uniform_atoms, U9_uniform_tolerance. -/
def U9_uniform : Prop := U9_uniform_atoms ∧ U9_uniform_tolerance

end CriticalFK.S17
