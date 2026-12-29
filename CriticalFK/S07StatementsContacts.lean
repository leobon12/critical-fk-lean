import CriticalFK.S07StatementsPolarity
import CriticalFK.S07DefsLimitLaws

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- L5.5c, pp.59–60: every prescribed stack/tip/endpoint link has equal
physical images, on one event for ALL occurrence pairs, including equal minima.
from: D5_2, L4.8, L5_4b, L5_4c, L5_5a; strict margins then mesh exhaustion. -/
def L5_5c : Prop := ∀ z Q, IsGeometricLimit z Q → ∀ᵐ w ∂Q,
  let b := limitBranch w
  ∀ u w : Occurrence (branchPath b), Contact (branchPath b) u w →
    occurrenceImage b u = occurrenceImage b w

/-- L5.5d, p.60: the quotient-to-physical map is a homeomorphism; all source
occurrences map to their actual images. The closed-skeleton fiber cover and
global singleton regular fibers are substantive proof obligations.
from: L5_4b, L5_4c, L5_4d, L5_5b, L5_5c, SphereMap_homeomorphism, X-Engelking. -/
def L5_5d : Prop := ∀ z Q, IsGeometricLimit z Q → ∀ᵐ w ∂Q,
  let b := limitBranch w
  ∃ A : AuxiliaryModel (branchPath b),
    TangentConfiguration (branchPath b) A ∧ PrimeSideModel (branchPath b) A ∧
    MooreDecomposition (branchPath b) A ∧
    ∃ F : AuxiliaryQuotient (branchPath b) A ≃ₜ AuxiliarySphere,
      (∀ u, F (auxiliaryProjection (branchPath b) A (A.occurrence u)) =
        OnePoint.some (occurrenceImage b u)) ∧
      ExactContacts b ∧ CompletedSimpleTrunk b ∧ JumpGeometry b

/-- L5.5, pp.57–60: physical equality is EXACTLY the contour relation, trunk
and jump boundaries are simple, and positive circles miss the outer circle.
from: D5_2, L5_4, L5_5a, L5_5b, L5_5c, L5_5d. -/
def L5_5 : Prop := ∀ z Q, IsGeometricLimit z Q → ∀ᵐ w ∂Q,
  let b := limitBranch w
  ExactContacts b ∧ Polarity (branchPath b) ∧ CompletedSimpleTrunk b ∧ JumpGeometry b

end CriticalFK.S07
