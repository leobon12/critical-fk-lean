import CriticalFK.I01DefsOrdinaryFields

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Ordinary companion extension, pp.125--128,148,161.
from: FieldCompanionExtension, OrdinaryExtractionExists,
NormalizedSphereLaw, S10.PreliminaryCoupling, kernel disintegration.
The sphere marginal is generally tilted by the ordinary Palm law; equality
to the area-one product law is deliberately not asserted. Nothing is said about the unit
transport (M02, 3), which nobody uses. Same text as OrdinaryFieldExtension_repaired. -/
def OrdinaryFieldExtension : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
    IsOrdinaryExtraction x →
    Measurable (ordinaryFieldTarget x) ∧
    (ordinaryFieldLaw x).map Prod.fst = x.law ∧
    IsOrdinaryExtraction (ordinaryFieldExtension x) ∧
    (∀ᵐ ω ∂ordinaryFieldLaw x,
      S10.Enumerates ω.2.2 (ordinaryFieldTarget x ω.1).2)

/-- Joint protected versions, pp.148--150,161--169.
from: OrdinaryFieldExtension, OrdinaryProfilesMeasurable, local field
restriction and scalar-pullback measurability. The exterior field carries
one global imaginary-field period, including on disconnected restrictions. -/
def OrdinaryRetainedMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
    IsOrdinaryExtraction x → Measurable (ordinaryFields x) ∧
      ∀ (ξ : ℝ) (g : S15.ShellGeometry) (s : S15.Shell), 0 < s.radius →
        Measurable (ordinaryInner x ξ g s) ∧
        Measurable (ordinaryExterior x ξ g s)

end CriticalFK.I01
