import CriticalFK.P73BridgeRelation

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {p : ℕ}

theorem bridgeRel_volume {D : PositiveDisk p} {b : BridgeData p} (h : BridgeRel D b) :
    diskVolume (.inr D) = diskVolume b.2.1 + diskVolume b.2.2 := by
  obtain ⟨e⟩ := h
  have hf := cycleCount_equiv (faceRotation (representative D.2.val).1.val)
    (bridgeJoinFace b.2.1 b.2.2) e.e e.face
  rw [cycleCount_rotation] at hf
  change Fintype.card (Face (representative D.2.val).1.val) = _ at hf
  change Fintype.card (Face (representative D.2.val).1.val) - 1 = _
  rw [hf]
  exact bridgeJoin_volume b.2.1 b.2.2

theorem bridgeRel_loops {D : PositiveDisk p} {b : BridgeData p} (h : BridgeRel D b) :
    diskLoops (.inr D) = diskLoops b.2.1 + diskLoops b.2.2 := by
  change loopCount (representative D.2.val) = _
  rw [enc_loopCount h.some]
  exact bridgeJoin_loops b.2.1 b.2.2

theorem bridgeEquiv_volume (D : BridgeDisk p) : diskVolume (.inr D.val) =
    diskVolume (bridgeEquiv p D).2.1 + diskVolume (bridgeEquiv p D).2.2 :=
  bridgeRel_volume (bridgeEquiv_spec D)

theorem bridgeEquiv_loops (D : BridgeDisk p) : diskLoops (.inr D.val) =
    diskLoops (bridgeEquiv p D).2.1 + diskLoops (bridgeEquiv p D).2.2 :=
  bridgeRel_loops (bridgeEquiv_spec D)

#print axioms bridgeEquiv_volume
#print axioms bridgeEquiv_loops
end CriticalFK.P73
