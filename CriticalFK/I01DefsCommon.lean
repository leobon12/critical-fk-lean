import CriticalFK.I01DefsVariational
import CriticalFK.I01DefsPrimaryCompanion
import CriticalFK.I01DefsFieldCompanion
import CriticalFK.I01DefsSurface

/-! Common spatial coupling and the actual local comparison readout. Later
metric assertions are conclusion predicates, never extraction assumptions. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- All coordinates restrict together; the limiting random surface is unchanged. -/
def SpatialData.restrict {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (r : ℕ → ℕ) : SpatialData Ω where
  index := x.index ∘ r
  law := x.law
  finite j := x.finite (r j)
  limit := x.limit
  placement ω j := x.placement ω (r j)

/-- Fixed numerical quantiles. Changing from the sufficiently small levels used
in the bootstrap to these levels is the named QuantileLevelChange obligation. -/
def fixedLevels : QuantileLevels := ⟨1/100, 1/100⟩

def A : ℕ → ℝ := quantileSequence fixedLevels

def b : ℕ → ℝ := costUnit fixedLevels

/-- Early common input. ConformalInput consists of density budgets and intrinsic
joint rectangle-germ data; it does not assert conformality or metric comparison.
Existence is a separate named obligation from Sections 5--8. -/
def IsCommonExtractionAt {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  IsSpatialExtraction x ∧ x.ConformalInput ∧ HasObservationLimits x T ∧
    HasVariationalLimits x T ∧ (HasPrimaryCompanion x ∧ HasUnitCompanion x T) ∧
    HasFieldCompanion x


/-- Before the Section 8 density and rectangle-germ arguments. Separating
this predicate prevents conformality from being used to construct its own input. -/
def IsEarlySpatialExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  IsSpatialExtraction x ∧ HasObservationLimits x T ∧ HasVariationalLimits x T ∧
    (HasPrimaryCompanion x ∧ HasUnitCompanion x T) ∧ HasFieldCompanion x ∧
    (∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
      (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩))

theorem commonExtraction_early {Ω : Type} [MeasurableSpace Ω]
    {x : SpatialData Ω} {T : ℕ → ℝ} (h : IsCommonExtractionAt x T) :
    IsEarlySpatialExtraction x T :=
  ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.1.1⟩

/-- The common extraction at the fixed actual winding quantile units. -/
def IsCommonExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : SpatialData Ω) : Prop := IsCommonExtractionAt x b

/-- The spatial query must avoid every fixed finite marked singularity. -/
def OrdinaryChart (q : WalkChart) : Prop :=
  IsCompact (closure (IGBlueprint.points q.1)) ∧
  ∀ i : Fin 3, ST2.standardMarks i ∉ IGBlueprint.pt '' closure (IGBlueprint.points q.1)

def localComparison {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (q : WalkChart) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :=
  comparison x.law x.index x.finite q (b ∘ x.index) ξ D x.state

/-- Conclusion on all ordinary charts with one deterministic factor. Offset
zero is deliberate: changing only the denominator is not a scale extraction. -/
def LocallyRigid {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (c : ℝ≥0) : Prop :=
  ∀ q : WalkChart, OrdinaryChart q →
    let z := localComparison x q ξ D
    S18.RigidAt (z.laws 0) (z.passage 0) (z.metric 0) c

theorem fixedLevels_positive : fixedLevels.Positive := by
  norm_num [fixedLevels, QuantileLevels.Positive]

theorem b_pos (n : ℕ) : 0 < b n := costUnit_pos _ _

end CriticalFK.I01
