import CriticalFK.S16DefsConformal
import CriticalFK.S16DefsGaussianSamplers
import CriticalFK.S16DefsLocalReaders

/-! Separate well-formedness obligations for total definitions. These are
propositions awaiting proofs, not assumptions used to construct the objects. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S16

/-- Positive finite input, including the exact marginal law of iid area marks.
from: general measure normalization and product-measure theorems. -/
def SamplerNormalization : Prop :=
  ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X), 0 < μ univ → μ univ < ∞ →
    IsProbabilityMeasure (samplingMeasure μ) ∧
    (∀ k, IsProbabilityMeasure (areaMarkSampler μ k)) ∧
    ∀ (k : ℕ) (i : Fin k), (areaMarkSampler μ k).map (fun a => a i) = samplingMeasure μ

/-- Central sampler normalization, measurability conditions and loop marginal.
The separation cut must have positive mass at almost every counted occurrence.
from: general kernel integration; U8.7c applies it to matched physical measures. -/
def CentralSamplerWellFormed : Prop :=
  ∀ (L X Θ : Type) [MeasurableSpace L] [StandardBorelSpace L]
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Θ] [StandardBorelSpace Θ]
    (ν : Measure L) (p m : L → Measure X) (phase : L → Measure Θ)
    (E : Set (X × X)), 0 < ν univ → ν univ < ∞ →
    Measurable p → Measurable m → Measurable phase → MeasurableSet E →
    (∀ᵐ l ∂ν, 0 < p l univ ∧ p l univ < ∞ ∧
      0 < m l univ ∧ m l univ < ∞ ∧ 0 < (p l).prod (m l) E ∧
      0 < phase l univ ∧ phase l univ < ∞) →
    IsProbabilityMeasure (centralSampler ν p m phase E) ∧
    (centralSampler ν p m phase E).map Prod.fst = samplingMeasure ν

/-- The raw tail paths are continuous, and all full-field sampler maps are
measurable into the owner's test-evaluation sigma algebra. No measurability
claim is inferred from a possibly default-valued Measure.map.
from: continuous Brownian paths, measurable field pullbacks and regular fields. -/
def GaussianSamplerWellFormed : Prop :=
  (∀ b x : ℝ, Measurable (fun w : S01.VectorPath =>
      continuousHalfVersion (tailHeight b x w)) ∧
    ∀ w t, continuousHalfVersion (tailHeight b x w) t = tailHeight b x w t) ∧
  Measurable (fun s : (S01.ShapeSample × ℝ) × ℝ =>
    S01.translateCylinder s.2 (shift (S01.cylinderShape 0 s.1.1) s.1.2)) ∧
  (∀ m K : ℝ, 0 < m → Measurable
    (fun s : (ℝ × ℝ) × SlabNoise => slabField m K s.1 s.2)) ∧
  (∀ (height position : Measure ℝ) [IsProbabilityMeasure height]
    [IsProbabilityMeasure position], IsProbabilityMeasure (maximumSampler height position)) ∧
  IsProbabilityMeasure bridgeMixture

/-- The reader has the intended measurable codomain, and the spatial tensor
reader is JOINTLY measurable before Fubini is used.
from: ball-measure evaluation, S01 chaos measurability, X-EL rectangle continuity. -/
def ReaderWellFormed : Prop :=
  (∀ (μ : Measure ℂ) [IsFiniteMeasure μ] (m η : ℝ),
    Measurable (logBallReader μ m η)) ∧ Measurable unitMass ∧
  (∀ (Ω : Type) [MeasurableSpace Ω]
    (f : Ω → ℕ → ST2.Sphere ≃ₜ ST2.Sphere),
    (∀ n, @Measurable Ω C(ST2.Sphere,ST2.Sphere) inferInstance (borel _)
      (fun ω => ⟨f ω n,(f ω n).continuous⟩)) →
    Measurable (fun p : Ω × ℂ => tensorReader (rectangleProfile (f p.1) p.2)))

end CriticalFK.S16
