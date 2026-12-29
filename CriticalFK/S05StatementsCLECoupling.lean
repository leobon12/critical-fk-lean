import CriticalFK.S05DefsCLECoupling
import CriticalFK.S05StatementsCLE

/-! Active whole-parent CLE interface. The boundary-target union in the
initial auxiliary draft is not used to reconstruct unseen components. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- Subcritical CLE input, p.39. Use ST3's central-charge-one Brownian
intensity multiplied by c(κ), retaining actual outermost clusters.
from: X-Sheffield-Werner, ST3 loop/intensity constructions. -/
def SubcriticalCLEConstruction : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 →
    SubcriticalSoup κ (subcriticalSoupLaw κ) ∧
    (∀ P, SubcriticalSoup κ P → P = subcriticalSoupLaw κ) ∧
    AEMeasurable outermostLoops (subcriticalSoupLaw κ) ∧
    (∀ᵐ S ∂subcriticalSoupLaw κ,
      ST3.IsOuterBoundaryCollection S (outermostLoops S)) ∧
    IsProbabilityMeasure (simpleCLELaw κ) ∧
    ∀ᵐ Γ ∂simpleCLELaw κ, Γ.IsSimpleDisjoint ∧
      ∀ i : ST3.Occurrence Γ, (ST3.occurrenceLoop i).trace ⊆ ST3.disk 1

/-- U4.4-exploration/P4.6 component clause, pp.39–42. The total joint-law
selector is a genuine coupling of the actual parent CLE with the PV branch,
including the full residual-loop Markov kernel after independent field
enlargement. This unconditional assertion contains the existence obligation.
from: X-MSW-percolations and SubcriticalCLEConstruction. -/
def ActualCLECoupling : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 → CLEBranchSpecification κ (cleBranchLaw κ)

/-- The whole geometric decoration input, including all independently sampled
nested interiors. The shared geometric marginal remains the PV branch.
from: SubcriticalCLEConstruction, ActualCLECoupling, FreshNestedSpecification. -/
def CompleteCLEDecoration : Prop :=
  SubcriticalCLEConstruction ∧ ActualCLECoupling ∧ FreshNestedSpecification

/-- U4.4-exploration, p.39: the loop soup identification, and one consistent family of
branches for every countable set of BOUNDARY targets. It is not claimed that the tours of
these branches are all loops of the CLE: they miss the components cut off by the trunk
without an arc of the original boundary. That the tours of a branch
are loops of the CLE, whose other loops are kept, is `ActualCLECoupling`.
from: X-MSW-percolations, X-Sheffield-Werner. -/
def CLETreeIdentification : Prop :=
  SubcriticalCLEConstruction ∧
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 → CountableTargetCoupling κ

/-- U4.4-exploration/P4.6, pp.39–42. Given the full observed geometric past,
all unobserved nonnested CLEs in the remaining and negative-cut components
are independent standard copies in their actual prime charts. Initial
independent field enlargement is included, so field-clock stops are covered.
This concerns residual loops of the SAME parent CLE. from: ActualCLECoupling. -/
def ComponentCLEMarkov : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 → HasComponentCLEKernel κ (cleBranchLaw κ)

/-- Measurability and correctness of the residual readout, pp.39–42.
from: ActualCLECoupling. -/
def CLEResidualReadout : Prop :=
  ∀ κ : ℝ, 8 / 3 < κ → κ < 4 →
    (∀ s n, AEMeasurable (fun p => residualAt p s n) (cleBranchLaw κ)) ∧
    ∀ᵐ p ∂cleBranchLaw κ, ∀ s n f,
      unexploredChart (fun _ => p.1) s n = some f →
      ResidualSpecification p.2 f (residualAt p s n)

/-- The full decoration part of U4.4-exploration, with the residual laws. -/
def CLEDecoration : Prop := CompleteCLEDecoration

example (h : ActualCLECoupling) : ComponentCLEMarkov ∧ CLEResidualReadout :=
  ⟨fun κ h1 h2 => (h κ h1 h2).2.2.2.1,
    fun κ h1 h2 => ⟨(h κ h1 h2).2.2.2.2.1, (h κ h1 h2).2.2.2.2.2.mono fun _ hp => hp.2⟩⟩

/-- Clocked marginal compatibility, pp.39–42. Keeping the full parent CLE
changes none of the quantum exploration data. This bridge is separate from
the unclocked CLE input to avoid a dependency cycle through clock recovery.
For almost every split, as ExplorationRegularity.
from: ActualCLECoupling, ExplorationRegularity. -/
def CLEMarginalCompatibility : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
    AEMeasurable (fun p : MarkedD × CLEBranch => pinchRun γ p.1 p.2.1)
      (decoratedBranchExperiment γ z) ∧
    decoratedExplorationLaw γ z = pinchExplorationLaw γ z

end CriticalFK.S05
