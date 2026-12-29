import CriticalFK.S01StatementsLocalLaws

/-! Explicit model bridges required by the selected total definitions. These
are additional proof obligations, not structure assumptions or library aliases. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S01

/-- Reference-law and pin witnesses, pp.11,13. from: X-GFF, smooth bump functions. -/
def ReferenceObjects : Prop :=
  IsProbabilityMeasure wholePlaneLaw ∧ LQGMetric.IsWholePlaneGFF id wholePlaneLaw ∧
  (∀ U : Window, (points U).Nonempty → ∃ ρ : Test U, (∫ z : ℂ, ρ z) = 1) ∧
  ∀ (U V : Window), V ≤ U → ∀ ρ : Test V,
    Measurable (fun h : Fld U => pin ρ (restrictField V h))

/-- The local true-circle version agrees with ST2's circle average on conull
continuous patches. This bridge is essential for ST2's exact derivative formula.
from: X-GFF circle-average construction and U2_1_CircleBounds. -/
def CircleVersionBridge : Prop :=
  ∀ (P : Measure PlaneField), IsProbabilityMeasure P → ∀ U : Window,
    LocalAC U (P.map (restrictField U)) →
      ∀ᵐ h ∂P, ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
        ∃ ε₀ > 0, ∀ z ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
          quantumCircle (restrictField U h) z ε = LQGMetric.circleAvg h ε z

/-- Positive area in flat cylinder charts equals the pullback of the measure
in exponential coordinates. from: U2_1_Subcritical, U2_1_Shift, U2_2_Coupling. -/
def CylinderChartCompatibility : Prop :=
  ∀ V : Window, InjOn Complex.exp (points V) →
    Measurable (cylinderChart V) ∧
    ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ a ≥ 0, ∀ᵐ ω ∂shapeLaw,
      normalizedChaos γ (cylinderChart V (cylinderShape a ω)) =
        pullArea V Complex.exp (shapeMeasure γ a ω)

end CriticalFK.S01
