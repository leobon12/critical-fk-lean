import CriticalFK.ST1Witnesses
import CriticalFK.ST1Interfaces

namespace CriticalFK.ST1

/-- The four occurrences in order: (dart side, face side) = 00,01,10,11. -/
def oneFlag (i : Fin 4) : Flag 1 :=
  ((0, decide (2 ≤ i.val)), decide (i.val % 2 = 1))

def oneFlagCode (t : Flag 1) : ℕ :=
  (if t.1.2 then 2 else 0) + (if t.2 then 1 else 0)

def gluingTable (σ : Rotation 1) (i : Fin 3) : List ℕ :=
  (List.finRange 4).map fun j => oneFlagCode (across σ i (oneFlag j))

theorem one_flags : Fintype.card (Flag 1) = 4 := by decide

theorem bridge_gluings :
    gluingTable oneBridge 0 = [3,2,1,0] ∧
    gluingTable oneBridge 1 = [1,0,3,2] ∧
    gluingTable oneBridge 2 = [1,0,3,2] := by decide

theorem loop_gluings :
    gluingTable oneLoop 0 = [3,2,1,0] ∧
    gluingTable oneLoop 1 = [3,2,1,0] ∧
    gluingTable oneLoop 2 = [1,0,3,2] := by decide

theorem one_interface_counts :
    interfaceCount oneBridge ∅ = 2 ∧
    interfaceCount oneBridge Finset.univ = 1 ∧
    interfaceCount oneLoop ∅ = 1 ∧
    interfaceCount oneLoop Finset.univ = 2 := by decide

/-- Bridge, A empty: components {00,01} and {10,11}. -/
theorem bridgeEmpty_interface_partition (t u : Flag 1) :
    (interfaceGraph oneBridge ∅).connectedComponentMk t =
      (interfaceGraph oneBridge ∅).connectedComponentMk u ↔ t.1.2 = u.1.2 := by
  rw [SimpleGraph.ConnectedComponent.eq]
  revert t u; decide

/-- Occupied loop: components {00,11} and {01,10}. -/
theorem loopFull_interface_partition (t u : Flag 1) :
    (interfaceGraph oneLoop Finset.univ).connectedComponentMk t =
      (interfaceGraph oneLoop Finset.univ).connectedComponentMk u ↔
        Bool.xor t.1.2 t.2 = Bool.xor u.1.2 u.2 := by
  rw [SimpleGraph.ConnectedComponent.eq]
  revert t u; decide

theorem bridgeFull_interface_connected (t u : Flag 1) :
    (interfaceGraph oneBridge Finset.univ).Reachable t u := by revert t u; decide

theorem loopEmpty_interface_connected (t u : Flag 1) :
    (interfaceGraph oneLoop ∅).Reachable t u := by revert t u; decide

#print axioms bridge_gluings
#print axioms loop_gluings
#print axioms one_interface_counts
#print axioms bridgeEmpty_interface_partition
#print axioms loopFull_interface_partition

end CriticalFK.ST1
