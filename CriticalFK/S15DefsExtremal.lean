import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Card
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Genuine arclength, with traversal multiplicity, and the variational definition
of extremal length (p. 138). The Borel path space has the uniform topology.
The multiplicity integral is also the extended convention for nonrectifiable
paths; it is not the integral of a derivative in an arbitrary clock. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.S15

abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Curve (X : Type*) [TopologicalSpace X] := C(Time, X)

instance curveMeasurable (X : Type*) [TopologicalSpace X] :
    MeasurableSpace (Curve X) := borel _
instance curveBorel (X : Type*) [TopologicalSpace X] : BorelSpace (Curve X) := ⟨rfl⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Count all visits, including repeated traversals; infinite fibres have value ∞. -/
def multiplicity (γ : Curve X) (x : X) : ℝ≥0∞ :=
  (γ ⁻¹' {x}).encard

/-- One-dimensional Hausdorff measure weighted by the number of visits. -/
def arcMeasure (γ : Curve X) : Measure X :=
  (Measure.hausdorffMeasure 1).withDensity (multiplicity γ)

def lineIntegral (ρ : X → ℝ≥0∞) (γ : Curve X) : ℝ≥0∞ :=
  ∫⁻ x, ρ x ∂arcMeasure γ

def energy (A : Measure X) (ρ : X → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, (ρ x)^2 ∂A

def AdmissibleDensity (A : Measure X) (ρ : X → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ 0 < energy A ρ ∧ energy A ρ < ∞

/-- Empty infima are ∞. A constant curve forces the numerator to vanish. -/
def extremalLength (A : Measure X) (Γ : Set (Curve X)) : ℝ≥0∞ :=
  ⨆ (ρ : X → ℝ≥0∞) (_ : AdmissibleDensity A ρ),
    (⨅ γ ∈ Γ, lineIntegral ρ γ)^2 / energy A ρ

/-- Total traffic measure; Borel measurability of the path-to-measure map is a
separate statement, not an assumption hidden in this definition. -/
def traffic (Q : Measure (Curve X)) : Measure X := Q.bind arcMeasure

/-- Mean length traffic with density σ. Almost every curve has finite length (p. 138): only on such curves is `arcMeasure`
measurable, and `traffic` of a law on nonrectifiable curves can be a junk value. -/
def IsTrafficDensity (A : Measure X) (Q : Measure (Curve X))
    (σ : X → ℝ≥0∞) : Prop :=
  Measurable σ ∧ (∀ᵐ γ : Curve X ∂Q, eVariationOn γ univ < ∞) ∧ traffic Q = A.withDensity σ

def restrictFlow (Q : Measure (Curve X)) (B : Set (Curve X)) : Measure (Curve X) :=
  (Q B)⁻¹ • Q.restrict B

def crossingFamily (U E F : Set X) : Set (Curve X) :=
  {γ | γ ⟨0, by norm_num⟩ ∈ E ∧ γ ⟨1, by norm_num⟩ ∈ F ∧
    ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ U}

/-- Diameter is in the reference metric, with all pairs of times allowed. -/
def advanceFamily {Y : Type*} [MetricSpace Y] (ψ : X → Y) (δ : ℝ) :
    Set (Curve X) := {γ | ∃ s t : Time, δ ≤ dist (ψ (γ s)) (ψ (γ t))}

/-- Reparametrized oriented subpath, including reversal. -/
def IsSubcurve (η γ : Curve X) : Prop :=
  ∃ f : C(Time, Time), (Monotone f ∨ Antitone f) ∧ η = γ.comp f

def MandatorySubcrossing (Γ Δ : Set (Curve X)) : Prop :=
  ∀ γ ∈ Γ, ∃ η ∈ Δ, IsSubcurve η γ

@[simp] theorem energy_zero (A : Measure X) : energy A (fun _ => 0) = 0 := by
  simp [energy]
@[simp] theorem lineIntegral_zero (γ : Curve X) : lineIntegral (fun _ => 0) γ = 0 := by
  simp [lineIntegral]
@[simp] theorem traffic_zero : traffic (0 : Measure (Curve X)) = 0 := by
  simp [traffic]
@[simp] theorem restrictFlow_zero (B : Set (Curve X)) :
    restrictFlow (0 : Measure (Curve X)) B = 0 := by simp [restrictFlow]

theorem crossingFamily_const (x : X) (U E F : Set X)
    (hU : x ∈ U) (hE : x ∈ E) (hF : x ∈ F) :
    ContinuousMap.const Time x ∈ crossingFamily U E F := by
  exact ⟨hE, hF, fun _ _ _ => hU⟩
end CriticalFK.S15
