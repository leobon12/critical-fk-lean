import CriticalFK.S15DefsBackground
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Conformal

/-! S15 statement packet 1, p.138. These are propositions, never proof axioms. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S15

/-- D8.1-EL, p.138. Genuine arclength with multiplicity gives measurable traffic
on the curves of finite length, correct length, clock invariance, and the extended empty-family convention.
Repaired G4: no arbitrary-clock derivative integral.
from: D7.3; X-EL, X-Measure. -/
def D8_1_EL : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X],
    Measurable (fun γ : {γ : Curve X // eVariationOn γ univ < ∞} => arcMeasure γ.1) ∧
    (∀ γ : Curve X, arcMeasure γ univ = eVariationOn γ univ) ∧
    (∀ (γ : Curve X) (f : C(Time, Time)), Function.Surjective f →
      (Monotone f ∨ Antitone f) → arcMeasure (γ.comp f) = arcMeasure γ) ∧
    (∀ x : X, arcMeasure (ContinuousMap.const Time x) = 0) ∧
    (∀ (A : Measure X), (∃ ρ, AdmissibleDensity A ρ) → extremalLength A ∅ = ∞) ∧
    (∀ (A : Measure X) (Γ Δ : Set (Curve X)), Γ ⊆ Δ →
      extremalLength A Δ ≤ extremalLength A Γ)

/-- U8.1-traffic, p.138. A unit flow bounds EL by traffic energy; restriction
costs at most p⁻², and measurable subpath selection decreases traffic.
Almost every curve is rectifiable: part of `IsTrafficDensity`.
from: D8.1-EL; X-Measure. -/
def U8_1_traffic : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) [SigmaFinite A] (Q : Measure (Curve X)) [IsProbabilityMeasure Q]
    (Γ : Set (Curve X)) (σ : X → ℝ≥0∞),
    MeasurableSet Γ → Q Γ = 1 → IsTrafficDensity A Q σ → energy A σ < ∞ →
    extremalLength A Γ ≤ energy A σ ∧
    (∀ B : Set (Curve X), MeasurableSet B → 0 < Q B →
      IsProbabilityMeasure (restrictFlow Q B) ∧
      traffic (restrictFlow Q B) ≤ (Q B)⁻¹ • traffic Q ∧
      extremalLength A (Γ ∩ B) ≤ (Q B)⁻¹ ^ 2 * energy A σ) ∧
    (∀ f : Curve X → Curve X, Measurable f →
      (∀ᵐ γ ∂Q, IsSubcurve (f γ) γ) → traffic (Q.map f) ≤ traffic Q)

/-- U8.1-conformal, p.138. Conformal background changes alter length and area
TOGETHER. The planar analytic clause gives actual arclength change of variables;
extended cone charts use the same local identity and exhaustion.
from: D8.1-EL; X-EL. -/
def U8_1_conformal : Prop :=
  (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (w : X → ℝ≥0∞), Measurable w →
    (∀ x, 0 < w x ∧ w x < ∞) → ∀ Γ : Set (Curve X),
      weightedEL A w Γ = extremalLength A Γ) ∧
  (∀ (U V : Set ℂ) (f : ℂ ≃ₜ ℂ), IsOpen U → IsOpen V →
    f '' U = V → DifferentiableOn ℂ f U →
    DifferentiableOn ℂ f.symm V →
    (∀ γ : Curve ℂ, (∀ t, γ t ∈ U) →
      arcMeasure ((⟨f, f.continuous⟩ : C(ℂ, ℂ)).comp γ) =
        ((arcMeasure γ).withDensity (fun z => ENNReal.ofReal ‖deriv f z‖)).map f) ∧
    (∀ Γ : Set (Curve ℂ), (∀ γ ∈ Γ, ∀ t, γ t ∈ U) →
      extremalLength (volume.restrict V) ((fun γ => (⟨f, f.continuous⟩ : C(ℂ, ℂ)).comp γ) '' Γ) =
        extremalLength (volume.restrict U) Γ))

/-- U8.1-reciprocity, p.138. Opposite Jordan quadrilateral and annular
through/essential-loop extremal lengths are finite, positive and reciprocal.
from: U8.1-conformal, U8.1-traffic; X-EL. -/
def U8_1_reciprocity : Prop :=
  (∀ q : Quadrilateral ℂ, q.Jordan →
    (∀ b, 0 < extremalLength volume (q.crossings b) ∧
      extremalLength volume (q.crossings b) < ∞) ∧
    extremalLength volume (q.crossings true) * extremalLength volume (q.crossings false) = 1) ∧
  (∀ a : JordanRing ℂ, a.Jordan →
    0 < extremalLength volume a.through ∧ extremalLength volume a.through < ∞ ∧
    0 < extremalLength volume a.essential ∧ extremalLength volume a.essential < ∞ ∧
    extremalLength volume a.through * extremalLength volume a.essential = 1)

/-- U8.1-series, p.138. Finitely many disjoint mandatory annular crossings add.
The quantified subcurve requirement rules out merely disjoint irrelevant bands.
from: D8.1-EL. -/
def U8_1_series : Prop :=
  ∀ (m : ℕ) (a : Fin m → JordanRing ℂ) (Γ : Set (Curve ℂ)),
    (∀ i, (a i).Jordan) →
    (∀ i j, i ≠ j → Disjoint (a i).domain (a j).domain) →
    (∀ i, MandatorySubcrossing Γ (a i).through) →
    (∑ i, extremalLength volume (a i).through) ≤ extremalLength volume Γ

local instance roundELMetric : MetricSpace ST2.Sphere := IGBlueprint.Lib.CurveBorel.sphMetric

/-- U8.1-continua, p.138. Two disjoint spherical continua of diameter at least
δ have uniformly bounded connecting EL. No additional confinement is imposed.
from: U8.1-conformal, U8.1-traffic; X-EL. -/
def U8_1_continua : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ E F : Set ST2.Sphere,
      IsCompact E → IsConnected E → IsCompact F → IsConnected F → Disjoint E F →
      δ ≤ Metric.diam E → δ ≤ Metric.diam F →
      extremalLength roundArea (crossingFamily univ E F) ≤ C

/-- U8.1-cylinder, p.138. Jordan annuli admit an exact minimum-energy Borel
unit flow. The second clause explicitly provides measurable approximate choices
for Borel random annuli, so outcome-by-outcome existence is not used as selection.
from: U8.1-conformal, U8.1-traffic; X-EL, X-Measure. -/
def U8_1_cylinder : Prop :=
  (∀ a : JordanRing ℂ, a.Jordan →
    ∃ (Q : Measure (Curve ℂ)) (σ : ℂ → ℝ≥0∞),
      IsProbabilityMeasure Q ∧ Q a.through = 1 ∧
      IsTrafficDensity volume Q σ ∧ energy volume σ = extremalLength volume a.through) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (a : Ω → JordanRing ℂ),
    Measurable a → (∀ ω, (a ω).Jordan) →
    ∀ η : ℝ, 0 < η →
    ∃ (Q : Ω → Measure (Curve ℂ)) (σ : Ω → ℂ → ℝ≥0∞),
      Measurable Q ∧ Measurable (Function.uncurry σ) ∧
      ∀ ω, IsProbabilityMeasure (Q ω) ∧ Q ω (a ω).through = 1 ∧
        IsTrafficDensity volume (Q ω) (σ ω) ∧
        energy volume (σ ω) ≤ ENNReal.ofReal (1 + η) * extremalLength volume (a ω).through)
end CriticalFK.S15
