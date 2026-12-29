import CriticalFK.S10DefsGraph

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- L6.9 breadth-first identification, pp. 98–99, including j=0 and infinity
for unreachable vertices. from: P6.1, U6.2c, D6.6 (repaired), E6.1, L6.8. -/
def L6_9_balls : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side, IsJordanWindow (sideWindow W s) →
    let G := graphAt J W s
    (∀ j : ℕ,
      pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) j =
        graphBall G j) ∧
    (∀ L M, G.adjacent L M → G.kind L ≠ G.kind M) ∧
    ∀ L, G.vertex L → graphDistance G L < ⊤

/-- L6.9 compactness and short local wall-arc connections. The nearby points
MUST belong to S_j; ambient nearby points need not lie on any wall.
from: P6.1. -/
def L6_9_local : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side, IsJordanWindow (sideWindow W s) →
    ∀ j : ℕ, IsCompact (graphBall (graphAt J W s) j) ∧
      ShortConnections (graphAt J W s) j

/-- L6.9 ordered finite-arc approximation and winding, pp. 98–99. Fréchet
distance retains traversal order. Arbitrary thin prescribed neighborhoods
and every protected compact set are included. This is existence, not an
unproved Borel selection claim. from: L6_9_local, L6_9_balls, L6.8. -/
def L6_9_approximation : Prop := ∀ᵐ J ∂auxiliaryLaw, ∀ W,
  Occurs (walls false J) W → ∀ s : Side, IsJordanWindow (sideWindow W s) →
    OrderedApproximation (graphAt J W s)

/-- L6.9, pp. 98–99. Half-layers are wall-graph balls, and finite actual arcs
approximate gasket paths with order and winding preserved.
from: L6_9_balls, L6_9_local, L6_9_approximation. -/
def L6_9 : Prop := L6_9_balls ∧ L6_9_local ∧ L6_9_approximation

end CriticalFK.S10
