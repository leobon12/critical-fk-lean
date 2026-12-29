import CriticalFK.S11DefsEnrichment
import CriticalFK.S11StatementsTargets

noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- U6.birthAttachments-geometry, pp. 107–108. Births use the actual S07
offspring and its cut time. A positive disk is first met there; a negative
loss disk has no later tip visit. A surviving original target set is one
open interval modulo its length-null ends. from: P5.3, P5.7, S07.L5_5d, S07.PrescribedRealization,
P6.7, L6.8. -/
def U6_birthAttachments_geometry : Prop :=
  ∀ z ∈ F04.positiveQuadrant, ∀ c : ℝ, ∀ᵐ w ∂S07.signedInputLaw z c,
    let b := S07.branchInField w.1 c w.2
    ∀ k ch, b.exploration.offspring k = some ch →
      b.exploration.geometry.trunk ch.time = ch.root ∧
      (ch.positive = true → ∀ t < ch.time,
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (ch.positive = false → ∀ t > ch.time, (t : ℝ≥0∞) < b.exploration.lifetime →
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (0 < b.parent.boundary (originalTargets ch) →
        ∃ I, inheritedInterval b ch = some I ∧ InheritedIntervalSpec b ch I)

/-- U6.birthAttachments-returns, pp. 107–108. An internal negative with
no inherited original-target interval is precisely a canonical return. Two
ordinary branches through the same child cut share their directed prefix.
from: P6.7, L6.8, P5.3, P5.7, S10.P5_7_line, P6.14. -/
def U6_birthAttachments_returns : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, ∀ s n j, Present d w.1 s n →
      let C := slotCaller d w.1 s n
      let b := fullBranch d w s n ((w.2 s n).2 j)
      ∀ k ch, b.exploration.offspring k = some ch →
        closure ((w.1.quantum s n).embed '' (ch.chart '' IGBlueprint.D)) ⊆ onSphere U →
        (ch.positive = false →
          (b.parent.boundary (originalTargets ch) = 0 ↔
            ∃ a, S10.IsReturn C.node.domain C.node.mean C.node.field a ∧
              onSphere (S10.sweepNode C.node.domain C.node.mean C.node.field a).domain =
                (w.1.quantum s n).embed '' (ch.chart '' IGBlueprint.D))) ∧
        ∀ j' k' ch',
          let b' := fullBranch d w s n ((w.2 s n).2 j')
          b'.exploration.offspring k' = some ch' →
          ch.chart '' IGBlueprint.D = ch'.chart '' IGBlueprint.D →
            ch.root = ch'.root ∧
            branchSegment b pt 0 ch.time = branchSegment b' pt 0 ch'.time

/-- U6.birthAttachments-finite, pp. 107–108. The SAME finite alternatives
jointly retain all targets, birth domains, sided pinch accesses, attachment
prefixes, inherited intervals and earlier-discovery tags. No separate
existential coupling is chosen for each target or child.
from: P6.14, S10.P5_7_line (the births are read from the S07 branch, the targets of P6.14
from the level line), P6.7, L6.8, P5.3, P5.7; X-MSW, X-ASW. -/
def U6_birthAttachments_finite : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, LocallyCoupledEndpoints d w K V U ∧ FiniteBirthFamilies d w K V U

/-- U6.birthAttachments-groupings, p. 108. On a matched segment inside U all but finitely
many jumps of the two branches cut off the same components. The length readouts compare the
increments off such finite sets.
from: P5.3, P5.7, P6.13, L6.8, U6.birthAttachments-geometry; X-Jordan. -/
def U6_birthAttachments_groupings : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ Q : Measure ComparisonSample, IsProbabilityMeasure Q → FreshEndpointCoupling P Q →
    ∀ᵐ w ∂Q, SegmentGroupings d w U

/-- U6.birthAttachments, pp. 107–108. Exact contact, interval and canonical
return identification accompany the single finite joint comparison.
from: P6.14, P6.7, L6.8, P5.3, P5.7; X-MSW, X-ASW. -/
def U6_birthAttachments : Prop :=
  U6_birthAttachments_geometry ∧ U6_birthAttachments_returns ∧ U6_birthAttachments_finite ∧
    U6_birthAttachments_groupings

end CriticalFK.S11
