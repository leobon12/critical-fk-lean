import CriticalFK.I01DefsOrdinaryProposals
import CriticalFK.I01DefsOrdinaryBorel

noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Fixed disintegration of the ordinary experiment, pp.151--154,162.
from: OrdinaryFieldExtension, OrdinaryRetainedMeasurable,
standard-Borel disintegration. Only the joint-law identity selects the kernel. -/
def OrdinaryGivenFields : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (x : OrdinaryData Ω), IsOrdinaryExtraction x →
      OrdinaryGivenFieldsSpec x (ordinaryGivenFields x)

/-- Global constant shifts preserve the supported field measure class,
pp.125--128,154,162. from: OrdinaryFieldExtension, the positive Gaussian
height density in ordinaryContinuumClass and its inverse shift.
This is not a nonconstant Weyl rule for graph profiles. -/
def OrdinaryHeightQuasiInvariant : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryData Ω),
    IsOrdinaryExtraction x → ∀ b : ℝ,
      (ordinaryFieldLaw x).map (fun ω => shiftedOrdinaryFields x ω b) ≪
        (ordinaryFieldLaw x).map (ordinaryFields x)

/-- Countable private proposals, pp.162--163.
from: OrdinaryGivenFields, OrdinaryHeightQuasiInvariant,
conditional countable product construction. Every shifted draw preserves
the requested two fields. Its maps remain auxiliary draws; they are not
asserted to have the unconditional original finite marginal. Same text as
OrdinaryProposalRealization_repaired (M02, 3). -/
def OrdinaryProposalRealization : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (x : OrdinaryData Ω), IsOrdinaryExtraction x →
      IsProbabilityMeasure (ordinaryProposalLaw x) ∧
      (ordinaryProposalLaw x).map Prod.fst = ordinaryFieldLaw x ∧
      IsOrdinaryExtraction (ordinaryProposalExtension x) ∧
      ∀ᵐ ω ∂ordinaryProposalLaw x, ∀ key : OrdinaryProposalKey,
        ordinaryFields x (ω.2 key) = shiftedOrdinaryFields x ω.1 key.2.2

end CriticalFK.I01
