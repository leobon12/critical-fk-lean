import CriticalFK.P73BridgeAssemblyPerm

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {p q : ℕ} (D : Disk p) (E : Disk q)

theorem bridgeJoin_connected (x y : BridgeDart D E) :
    Quot.mk (rotationRelation (bridgeJoinRotation D E) (bridgeJoinFlip D E)) x =
      Quot.mk (rotationRelation (bridgeJoinRotation D E) (bridgeJoinFlip D E)) y := by
  let R := rotationRelation (bridgeJoinRotation D E) (bridgeJoinFlip D E)
  let qD : Quot (rotationRelation (capRotation D) (capFlip D)) → Quot R :=
    Quot.lift (fun a => Quot.mk R (.inl a)) (by
      rintro a b (rfl | rfl)
      · exact Quot.sound (Or.inl rfl)
      · rcases a with a | u
        · exact Quot.sound (Or.inr (bridgeJoinFlip_left D E a))
        · rfl)
  let qE : Quot (rotationRelation (capRotation E) (capFlip E)) → Quot R :=
    Quot.lift (fun a => Quot.mk R (.inr a)) (by
      rintro a b (rfl | rfl)
      · exact Quot.sound (Or.inl rfl)
      · rcases a with a | u
        · exact Quot.sound (Or.inr (bridgeJoinFlip_right D E a))
        · rfl)
  have hnew : Quot.mk R (.inl (.inr ())) = Quot.mk R (.inr (.inr ())) :=
    Quot.sound (Or.inr (bridgeJoinFlip_left_new D E))
  have h (a : BridgeDart D E) : Quot.mk R a = Quot.mk R (.inr (.inr ())) := by
    cases a with
    | inl a => exact (congrArg qD (cap_connected D a (.inr ()))).trans hnew
    | inr a => exact congrArg qE (cap_connected E a (.inr ()))
  exact (h x).trans (h y).symm

theorem cycleCount_eq_quot {α : Type} [Finite α] (f : Perm α) :
    cycleCount f = Nat.card (Quot (P72.step f)) := Nat.card_congr (P72.compEquiv _)

theorem bridgeJoin_planar : P72.APlanar (bridgeJoinFlip D E) (bridgeJoinFace D E)
    (diskEdges D + diskEdges E + 1) := by
  refine ⟨rotation_connected_to_faces _ _ (bridgeJoin_connected D E), ?_⟩
  have hv : P72.vrot (bridgeJoinFlip D E) (bridgeJoinFace D E) = bridgeJoinRotation D E := by
    apply Equiv.ext
    intro a
    change bridgeJoinFlip D E ((bridgeJoinFace D E).symm a) = bridgeJoinRotation D E a
    change bridgeJoinFlip D E ((bridgeJoinFlip D E).symm (bridgeJoinRotation D E a)) = _
    exact apply_symm_apply _ _
  rw [hv, ← cycleCount_eq_quot, ← cycleCount_eq_quot]
  exact bridgeJoin_euler D E

theorem diskFlipPerm_crossed {r : ℕ} (C : Disk r) (a : DiskDart C) :
    diskCrossed C (diskFlipPerm C a) ↔ diskCrossed C a := by
  cases C with
  | inl u => exact Fin.elim0 a
  | inr C => rfl

theorem bridgeJoin_crossed_flip (a : BridgeDart D E) :
    bridgeJoinCrossed D E (bridgeJoinFlip D E a) ↔ bridgeJoinCrossed D E a := by
  rcases a with (a | u) | (a | u)
  · rw [bridgeJoinFlip_left]
    exact diskFlipPerm_crossed D a
  · cases u
    rw [bridgeJoinFlip_left_new]
    rfl
  · rw [bridgeJoinFlip_right]
    exact diskFlipPerm_crossed E a
  · cases u
    rw [bridgeJoinFlip_right_new]
    rfl

def bridgeJoinSize : ℕ+ := ⟨diskEdges D + diskEdges E + 1, by omega⟩

theorem bridgeJoin_realize : ∃ T : Decorated (bridgeJoinSize D E),
    Nonempty (P72.Enc T (bridgeJoinFlip D E) (bridgeJoinFace D E)
      (bridgeJoinCrossed D E) (.inr (.inr ()))) :=
  P72.realize _ _ _ _ (bridgeJoinFlip_involutive D E) (bridgeJoinFlip_ne D E)
    (bridgeJoin_crossed_flip D E) (bridgeJoin_card D E) (bridgeJoin_planar D E)

#print axioms bridgeJoin_planar
#print axioms bridgeJoin_realize
end CriticalFK.P73
