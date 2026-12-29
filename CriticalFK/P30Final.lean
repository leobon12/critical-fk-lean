import CriticalFK.P30Traffic
import CriticalFK.P30Same
import CriticalFK.P30Small
import CriticalFK.P30RingRec
import CriticalFK.P30Cont
import CriticalFK.P30Ten2
import CriticalFK.P30Weak2
import CriticalFK.S16StatementsConformal
import CriticalFK.S16StatementsRing

/-! P30: all final theorems in one import. Each example has the text of `P30Statement`, copied by a
program; the axioms are printed. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P30
open CriticalFK.S15

example (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun γ : {γ : Curve X // eVariationOn γ univ < ∞} => arcMeasure γ.1) ∧
    (∀ γ : Curve X, arcMeasure γ univ = eVariationOn γ univ) ∧
    (∀ (γ : Curve X) (f : C(Time, Time)), Function.Surjective f →
      (Monotone f ∨ Antitone f) → arcMeasure (γ.comp f) = arcMeasure γ) ∧
    (∀ x : X, arcMeasure (ContinuousMap.const Time x) = 0) ∧
    (∀ (A : Measure X), (∃ ρ, AdmissibleDensity A ρ) → extremalLength A ∅ = ∞) ∧
    (∀ (A : Measure X) (Γ Δ : Set (Curve X)), Γ ⊆ Δ →
      extremalLength A Δ ≤ extremalLength A Γ) :=
  arclength X

example (X : Type) [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) [SigmaFinite A] (Q : Measure (Curve X)) [IsProbabilityMeasure Q]
    (Γ : Set (Curve X)) (σ : X → ℝ≥0∞) (hrect : ∀ᵐ γ : Curve X ∂Q, eVariationOn γ univ < ∞) :
    MeasurableSet Γ → Q Γ = 1 → IsTrafficDensity A Q σ → energy A σ < ∞ →
    extremalLength A Γ ≤ energy A σ ∧
    (∀ B : Set (Curve X), MeasurableSet B → 0 < Q B →
      IsProbabilityMeasure (restrictFlow Q B) ∧
      traffic (restrictFlow Q B) ≤ (Q B)⁻¹ • traffic Q ∧
      extremalLength A (Γ ∩ B) ≤ (Q B)⁻¹ ^ 2 * energy A σ) ∧
    (∀ f : Curve X → Curve X, Measurable f →
      (∀ᵐ γ ∂Q, IsSubcurve (f γ) γ) → traffic (Q.map f) ≤ traffic Q) :=
  traffic_bound X A Q Γ σ hrect

example (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (A : Measure X)
    (Γ Δ : Set (Curve X)) (h : MandatorySubcrossing Γ Δ) :
    extremalLength A Δ ≤ extremalLength A Γ :=
  comparison X A Γ Δ h

example (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (m : ℕ) (U : Fin m → Set X) (Δ : Fin m → Set (Curve X)) (Γ : Set (Curve X))
    (hU : ∀ i, MeasurableSet (U i)) (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hΔ : ∀ i, ∀ γ ∈ Δ i, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U i)
    (hΓ : ∀ i, MandatorySubcrossing Γ (Δ i)) :
    ∑ i, extremalLength A (Δ i) ≤ extremalLength A Γ :=
  series_general X A m U Δ Γ hU hd hΔ hΓ

example : S15.U8_1_series :=
  series

example : S16.DensityVariationalBound :=
  variational

example : S15.U8_1_conformal :=
  conformal

example {U V : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hb : BijOn f U V) (Γ Δ : Set (Curve ℂ))
    (hΓ : ∀ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U)
    (hΔ : ∀ γ ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ V)
    (hΓΔ : ∀ γ ∈ Γ, ∃ η ∈ Δ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t))
    (hΔΓ : ∀ η ∈ Δ, ∃ γ ∈ Γ, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → η t = f (γ t)) :
    extremalLength volume Δ = extremalLength volume Γ :=
  conformal_on hU hf hb Γ Δ hΓ hΔ hΓΔ hΔΓ

example : S15.U8_1_reciprocity :=
  reciprocity

example (q : ℕ → Quadrilateral ℂ) (q₀ : Quadrilateral ℂ)
    (hq : ∀ n, (q n).Jordan) (hq₀ : q₀.Jordan)
    (hlim : TendstoUniformly (fun n => (q n).map) q₀.map atTop) (b : Bool) :
    Tendsto (fun n => extremalLength volume ((q n).crossings b)) atTop
      (𝓝 (extremalLength volume (q₀.crossings b))) :=
  quad_continuity q q₀ hq hq₀ hlim b

example : S16.U8_5c :=
  tensor_recovery

example (U : Window) (f : ℂ → ℂ) (hc : ContinuousOn f (points U))
    (hW : S16.W12On U f)
    (hd : ∀ᵐ x ∂volume.restrict (points U), DifferentiableAt ℝ f x ∧
      0 < (S16.differentialMatrix (fderiv ℝ f x)).det ∧ S16.fieldDistortion f x = 1) :
    DifferentiableOn ℂ f (points U) :=
  holomorphic_of_distortion_one U f hc hW hd

end CriticalFK.P30

#print axioms CriticalFK.P30.arclength
#print axioms CriticalFK.P30.traffic_bound
#print axioms CriticalFK.P30.comparison
#print axioms CriticalFK.P30.series_general
#print axioms CriticalFK.P30.series
#print axioms CriticalFK.P30.variational
#print axioms CriticalFK.P30.conformal
#print axioms CriticalFK.P30.conformal_on
#print axioms CriticalFK.P30.reciprocity
#print axioms CriticalFK.P30.quad_continuity
#print axioms CriticalFK.P30.tensor_recovery
#print axioms CriticalFK.P30.holomorphic_of_distortion_one
