import CriticalFK.S13DefsSelection
import CriticalFK.S13StatementsArea

noncomputable section
open MeasureTheory Set
namespace CriticalFK.S13

-- The countable option code has the full (discrete) sigma algebra.
local instance : MeasurableSpace (Option ℕ) := ⊤

/-- U7.4-selection, pp.126–127. The first successful chart/reservoir in a
countable measurable library is Borel, with an explicit disjoint success
partition. Failed selections return none. from: countable measurable operations.
This fixes the selection rule implicit in L7.18 and P7.19. -/
def U7_4_selection : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (good : X → ℕ → Prop),
    (∀ k, MeasurableSet {x | good x k}) →
    Measurable (fun x => S09.firstAccept (good x)) ∧
    (∀ k, MeasurableSet (successPiece good k)) ∧
    Pairwise (fun j k => Disjoint (successPiece good j) (successPiece good k)) ∧
    (⋃ k, successPiece good k) = {x | ∃ k, good x k}

/-- P7.19-success, pp.126–127. For EACH finite input cylinder, outside-selected
nuisance reservoirs exhaust the unit-area law, including all retained payloads
in the fresh-law comparison. The selection may depend on the cylinder index.
from: L7.6, P5.18, P3.1, U7.4-reservoir-fresh, U7.4-selection.
The outside carrier contains no reservoir interior. `good` includes positive
perimeter windows, strict birth tests and disjointness from every retained block. -/
def P7_19_success {Ω B : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    (unitArea : Measure Ω) (outside : ℕ → Ω → B) (good : ℕ → B → ℕ → Prop) : Prop :=
  (∀ c, Measurable (outside c)) ∧
  (∀ c k, MeasurableSet {b | good c b k}) ∧
  ∀ c, ∀ᵐ ω ∂unitArea, ∃ k, good c (outside c ω) k

end CriticalFK.S13
