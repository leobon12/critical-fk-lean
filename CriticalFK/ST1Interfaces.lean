import CriticalFK.ST1LoopSpace
import CriticalFK.ST1Uniformization
import Mathlib.Tactic.Linarith

namespace CriticalFK.ST1

/-- Every flag contains one interface segment. One endpoint is on vf. The
other is on ef for an occupied edge and ve for an unoccupied edge. -/
def interfaceGraph {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    SimpleGraph (Flag n) :=
  relationGraph fun t u => across σ 1 t = u ∨
    across σ (if t.1.1 ∈ A then 0 else 2) t = u

instance {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :
    DecidableRel (interfaceGraph σ A).Adj :=
  inferInstanceAs (DecidableRel (relationGraph _).Adj)

abbrev Interface {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) :=
  (interfaceGraph σ A).ConnectedComponent

def interfaceCount {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n)) : ℕ :=
  Fintype.card (Interface σ A)

noncomputable section
open Set Topology
open scoped Classical

/-- From the vf endpoint to the other endpoint. Values are (lambda_e,lambda_f). -/
def segmentPoint {n : ℕ+} (A : Finset (Edge n)) (t : Flag n)
    (s : unitInterval) : Triangle :=
  if t.1.1 ∈ A then ⟨(2 * s.val / 3, 1 / 3), by
    have h0 := s.property.1; have h1 := s.property.2
    change 0 ≤ 2 * s.val / 3 ∧ 0 ≤ (1 : ℝ) / 3 ∧ 2 * s.val / 3 + 1 / 3 ≤ 1
    constructor; · linarith
    constructor <;> linarith⟩
  else ⟨(s.val / 3, (1 - s.val) / 3), by
    have h0 := s.property.1; have h1 := s.property.2
    change 0 ≤ s.val / 3 ∧ 0 ≤ (1 - s.val) / 3 ∧ s.val / 3 + (1 - s.val) / 3 ≤ 1
    constructor; · linarith
    constructor <;> linarith⟩

/-- Each occurrence is a component of the finite segment gluing, before any
uniformization or quotient of loops. -/
def interfaceTrace {n : ℕ+} (σ : Rotation n) (A : Finset (Edge n))
    (c : Interface σ A) : Set (FlagSphere σ) :=
  {x | ∃ t : Flag n, (interfaceGraph σ A).connectedComponentMk t = c ∧
    ∃ s : unitInterval, x = flagInclusion σ t (segmentPoint A t s)}

/-! The facts about these objects are proved in other files: the loops
which parametrize the interfaces are defined in `ST4Finite` (`ST4.finiteLoops`, `ST4.loopCollection`); they exist and are
unique up to parametrization (`P266.interfaceLoopsExist`, `P266.interfaceLoopsUnique`). -/

end
end CriticalFK.ST1
