import CriticalFK.P73CapColors
import CriticalFK.P73BridgeAssemblyPlanar

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {p q : ℕ} (D : Disk p) (E : Disk q)

theorem bridgeJoinFace_joined : bridgeJoinFace D E =
    joinedPerm (capFace D) (capFace E) (.inr ()) (.inr ()) := bridgeJoinFace_eq D E

theorem bridgeJoinCrossed_left (a : CapDart D) :
    bridgeJoinCrossed D E (.inl a) ↔ capCrossed D a := by cases a <;> rfl

theorem bridgeJoinCrossed_right (a : CapDart E) :
    bridgeJoinCrossed D E (.inr a) ↔ capCrossed E a := by cases a <;> rfl

theorem bridgeJoin_vrot : P72.vrot (bridgeJoinFlip D E) (bridgeJoinFace D E) =
    bridgeJoinRotation D E := by
  apply Equiv.ext
  intro a
  change bridgeJoinFlip D E ((bridgeJoinFlip D E).symm (bridgeJoinRotation D E a)) = _
  exact apply_symm_apply _ _

theorem bridgeJoin_abstract : AbstractDisk (p + q + 2) (bridgeJoinFlip D E)
    (bridgeJoinFace D E) (bridgeJoinCrossed D E) (.inr (.inr ())) := by
  have hPL : (fun a => bridgeJoinCrossed D E (.inl a)) = capCrossed D :=
    funext (fun a => propext (bridgeJoinCrossed_left D E a))
  have hPR : (fun a => bridgeJoinCrossed D E (.inr a)) = capCrossed E :=
    funext (fun a => propext (bridgeJoinCrossed_right D E a))
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [bridgeJoinFace_joined, cycleSize_join_root, capFace_root_size, capFace_root_size]
    omega
  · rw [bridgeJoinFace_joined, crossedCycleSize_join_root, hPL, hPR,
      capFace_root_crossed, capFace_root_crossed, Nat.add_zero]
  · rintro (a | a) ha
    · rw [bridgeJoinFace_joined, joinedPerm_root_left] at ha
      have hh := capFace_other D a ha
      constructor
      · rw [bridgeJoinFace_joined, cycleSize_join_other_left _ _ _ _ _ ha]
        exact hh.1
      · rw [bridgeJoinFace_joined]
        have he := Nat.card_congr (joinedOtherLeftEquiv (capFace D) (capFace E)
          (.inr ()) (.inr ()) a ha (bridgeJoinCrossed D E))
        change crossedCycleSize _ _ _ = crossedCycleSize _ _ _ at he
        rw [he, hPL]
        exact hh.2
    · rw [bridgeJoinFace_joined, joinedPerm_root_right] at ha
      have hh := capFace_other E a ha
      constructor
      · rw [bridgeJoinFace_joined, cycleSize_join_other_right _ _ _ _ _ ha]
        exact hh.1
      · rw [bridgeJoinFace_joined]
        have he := Nat.card_congr (joinedOtherRightEquiv (capFace D) (capFace E)
          (.inr ()) (.inr ()) a ha (bridgeJoinCrossed D E))
        change crossedCycleSize _ _ _ = crossedCycleSize _ _ _ at he
        rw [he, hPR]
        exact hh.2
  · obtain ⟨cD, hvD, hxD, hbD⟩ := cap_coloring D
    obtain ⟨cE, hvE, hxE, hbE⟩ := cap_coloring E
    refine ⟨Sum.elim cD cE, ?_, ?_, ?_⟩
    · rw [bridgeJoin_vrot]
      rintro (a | a)
      · exact hvD a
      · exact hvE a
    · rintro ((a | u) | (a | u))
      · rw [bridgeJoinFlip_left]
        exact hxD (.inl a)
      · cases u
        rw [bridgeJoinFlip_left_new]
        change False ↔ cD (.inr ()) ≠ cE (.inr ())
        rw [hbD _ Perm.SameCycle.rfl, hbE _ Perm.SameCycle.rfl]
        simp
      · rw [bridgeJoinFlip_right]
        exact hxE (.inl a)
      · cases u
        rw [bridgeJoinFlip_right_new]
        change False ↔ cE (.inr ()) ≠ cD (.inr ())
        rw [hbE _ Perm.SameCycle.rfl, hbD _ Perm.SameCycle.rfl]
        simp
    · rintro (a | a) ha
      · rw [bridgeJoinFace_joined, joinedPerm_root_left] at ha
        exact hbD a ha
      · rw [bridgeJoinFace_joined, joinedPerm_root_right] at ha
        exact hbE a ha

theorem bridgeJoin_isDisk {T : Decorated (bridgeJoinSize D E)}
    (e : P72.Enc T (bridgeJoinFlip D E) (bridgeJoinFace D E)
      (bridgeJoinCrossed D E) (.inr (.inr ()))) : IsDisk (p + q + 2) T :=
  abstractDisk_isDisk e (bridgeJoin_abstract D E)

def bridgeJoinDisk : Disk (p + q + 2) :=
  diskOfDecorated (bridgeJoin_realize D E).choose
    (bridgeJoin_isDisk D E (bridgeJoin_realize D E).choose_spec.some)

theorem bridgeJoinDisk_volume : diskVolume (bridgeJoinDisk D E) = diskVolume D + diskVolume E := by
  unfold bridgeJoinDisk
  rw [diskOfDecorated_volume]
  let e := (bridgeJoin_realize D E).choose_spec.some
  have hf := cycleCount_equiv (faceRotation (bridgeJoin_realize D E).choose.1.val)
    (bridgeJoinFace D E) e.e e.face
  rw [cycleCount_rotation] at hf
  rw [show Fintype.card (Face (bridgeJoin_realize D E).choose.1.val) =
    cycleCount (bridgeJoinFace D E) from hf]
  exact bridgeJoin_volume D E

#print axioms bridgeJoin_abstract
#print axioms bridgeJoinDisk
#print axioms bridgeJoinDisk_volume
end CriticalFK.P73
