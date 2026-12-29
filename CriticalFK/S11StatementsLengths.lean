import CriticalFK.S11StatementsBirths
import CriticalFK.S11StatementsClocks

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- U6.lengthReadout-coverage, p. 108. The strictly inherited open height
intervals partition the measured frontier modulo a Lebesgue-null set,
simultaneously at surviving pre/post states, with explicit jump apertures.
Diffuseness alone is not the omitted-height assertion.
from: L5.1, P5.3, U6.birthAttachments. -/
def U6_lengthReadout_coverage : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ᵐ v ∂S07.cornerLaw z, FrontierCoverage v

/-- U6.lengthReadout-comparison, p. 108. Same-bank boundary measures agree;
frontiers are inherited-interval sums. Matched local full segments have
equal swept increments after deleting any finite sets of jumps which contain all jumps
without a common component; that such sets exist is `U6_birthAttachments_groupings`.
Absolute initial lengths are asserted only for equal whole internal
frontiers, including tip and target accesses. The clock clause has no
absolute exterior origin. from: L4.5, L5.1, P5.3, U6.birthAttachments,
U6.clockReadout; X-BoundaryGMC. -/
def U6_lengthReadout_comparison : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, LocalLengthReadouts d w U

/-- U6.lengthReadout, p. 108. Coverage and actual common-field readout are
separate obligations. This is the repaired domain-with-frontiers scope of
the printed length assertion. from: L4.5, L5.1, P5.3,
U6.birthAttachments, U6.clockReadout; X-BoundaryGMC. -/
def U6_lengthReadout : Prop := U6_lengthReadout_coverage ∧ U6_lengthReadout_comparison

/-- U6.clockReadout-callers, p. 108. Transfer the uniform raw/conditioned
clock statement to every actual caller and dense ordinary target on one
event, preserving arbitrary finite crossing deletions.
from: U6.clockReadout, P5.3, P5.7, U6.sourcePools. -/
def U6_clockReadout_callers : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, LocalClocks d w

/-- C6.15-future, pp. 107–108. Each complete internal caller has the same
entire S07 descendant exploration under common length fractions. Fractions
are an independent product over all finite descendant words; root sources
are the previously coupled sources, not new samples. Equality is in physical
domains, ordinary parameterized paths and lengths, with charts discarded.
from: P5.7, P6.14, U6.birthAttachments, U6.lengthReadout, U6.clockReadout. -/
def C6_15_future : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, ∀ V, LocallyCoupledEndpoints d w K V U →
      CanonicalInternalFutures d w U ∧
      ∀ᵐ u ∂S07.freshTreeUniforms, SharedInternalFutures d w U u

/-- C6.15-joint, pp. 107–108. ONE coupling simultaneously carries the
finite full-family birth/target alternatives, all internal frontier and
local increment readouts, elapsed clocks and common internal futures.
from: U6.birthAttachments, U6.lengthReadout, U6.clockReadout, P5.7. -/
def C6_15_joint : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, LocallyCoupledEndpoints d w K V U ∧ FiniteBirthFamilies d w K V U ∧
        LocalLengthReadouts d w U ∧ SegmentGroupings d w U ∧ LocalClocks d w ∧
        CanonicalInternalFutures d w U ∧
        ∀ᵐ u ∂S07.freshTreeUniforms, SharedInternalFutures d w U u

/-- C6.15, pp. 107–108. Births, lengths, elapsed clocks, internal future
trees and constant Weyl scaling. No assertion specifies an exterior-origin
additive length or clock offset. from: P6.14, U6.birthAttachments,
U6.lengthReadout, U6.clockReadout, U6.weylLength, P5.7. -/
def C6_15 : Prop := C6_15_joint ∧ U6_weylLength

end CriticalFK.S11
