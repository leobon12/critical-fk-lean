import CriticalFK.ST1Combinatorics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace CriticalFK.ST1

/-- The one-edge bridge has two vertices and one face. -/
def oneBridge : Rotation 1 := 1
/-- The one-edge loop has one vertex and two faces. -/
def oneLoop : Rotation 1 := edgeFlip 1

theorem oneBridge_planar : Planar oneBridge := by decide
theorem oneLoop_planar : Planar oneLoop := by decide

def bridgeEmpty : Decorated 1 := (⟨oneBridge, oneBridge_planar⟩, ∅)
def bridgeFull : Decorated 1 := (⟨oneBridge, oneBridge_planar⟩, Finset.univ)
def loopEmpty : Decorated 1 := (⟨oneLoop, oneLoop_planar⟩, ∅)
def loopFull : Decorated 1 := (⟨oneLoop, oneLoop_planar⟩, Finset.univ)

/-- Columns are |V|, |F|, |A|, k(A), k(A*), ell, and 2^ell. -/
def statistics {n : ℕ+} (x : Decorated n) : List ℕ :=
  [vertexCount x.1.val, vertexCount (faceRotation x.1.val), x.2.card,
   k x.1.val x.2, k (faceRotation x.1.val) (dualEdges x.2),
   ell x.1.val x.2, weight x.1.val x.2]

theorem bridgeEmpty_statistics : statistics bridgeEmpty = [2,1,0,2,1,2,4] := by decide
theorem bridgeFull_statistics : statistics bridgeFull = [2,1,1,1,1,1,2] := by decide
theorem loopEmpty_statistics : statistics loopEmpty = [1,2,0,1,1,1,2] := by decide
theorem loopFull_statistics : statistics loopFull = [1,2,1,1,2,2,4] := by decide

theorem one_ell_identity : ∀ x : Decorated 1,
    ell x.1.val x.2 + vertexCount x.1.val = 2 * k x.1.val x.2 + x.2.card := by decide

theorem card_F_one : Fintype.card (F 1) = 4 := by decide

theorem card_planar_two : Fintype.card (PlanarMap 2) = 18 := by decide

set_option maxRecDepth 4096 in
theorem card_F_two : Fintype.card (F 2) = 36 := by decide

#print axioms oneBridge_planar
#print axioms oneLoop_planar
#print axioms bridgeEmpty_statistics
#print axioms bridgeFull_statistics
#print axioms loopEmpty_statistics
#print axioms loopFull_statistics
#print axioms one_ell_identity
#print axioms card_F_one
#print axioms card_F_two

end CriticalFK.ST1
