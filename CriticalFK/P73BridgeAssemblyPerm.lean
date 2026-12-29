import CriticalFK.P73CapConnectivity

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {p q : ℕ} (D : Disk p) (E : Disk q)

abbrev BridgeDart := CapDart D ⊕ CapDart E

def bridgeJoinRotation : Perm (BridgeDart D E) := sumCongr (capRotation D) (capRotation E)

def bridgeJoinFlip : Perm (BridgeDart D E) :=
  sumCongr (capFlip D) (capFlip E) *
    @swap (BridgeDart D E) (Classical.decEq _) (.inl (.inr ())) (.inr (.inr ()))

def bridgeJoinFace : Perm (BridgeDart D E) :=
  (bridgeJoinRotation D E)⁻¹ * bridgeJoinFlip D E

def bridgeJoinCrossed : BridgeDart D E → Prop
  | .inl (.inl a) => diskCrossed D a
  | .inr (.inl a) => diskCrossed E a
  | _ => False

theorem bridgeJoinFlip_left_new :
    bridgeJoinFlip D E (.inl (.inr ())) = .inr (.inr ()) := by
  simp [bridgeJoinFlip, capFlip_new]

theorem bridgeJoinFlip_right_new :
    bridgeJoinFlip D E (.inr (.inr ())) = .inl (.inr ()) := by
  simp [bridgeJoinFlip, capFlip_new]

theorem bridgeJoinFlip_left (a : DiskDart D) :
    bridgeJoinFlip D E (.inl (.inl a)) = .inl (.inl (diskFlipPerm D a)) := by
  simp [bridgeJoinFlip, swap_apply_of_ne_of_ne, capFlip]

theorem bridgeJoinFlip_right (a : DiskDart E) :
    bridgeJoinFlip D E (.inr (.inl a)) = .inr (.inl (diskFlipPerm E a)) := by
  simp [bridgeJoinFlip, swap_apply_of_ne_of_ne, capFlip]

theorem bridgeJoinFlip_involutive : Function.Involutive (bridgeJoinFlip D E) := by
  rintro ((a | ⟨⟩) | (a | ⟨⟩))
  · rw [bridgeJoinFlip_left, bridgeJoinFlip_left]
    have h := capFlip_involutive D (.inl a)
    exact congrArg Sum.inl h
  · rw [bridgeJoinFlip_left_new, bridgeJoinFlip_right_new]
  · rw [bridgeJoinFlip_right, bridgeJoinFlip_right]
    have h := capFlip_involutive E (.inl a)
    exact congrArg Sum.inr h
  · rw [bridgeJoinFlip_right_new, bridgeJoinFlip_left_new]

theorem bridgeJoinFlip_ne (a : BridgeDart D E) : bridgeJoinFlip D E a ≠ a := by
  rcases a with (a | ⟨⟩) | (a | ⟨⟩)
  · rw [bridgeJoinFlip_left]
    intro h
    have he : capFlip D (.inl a) = .inl a := Sum.inl.inj h
    exact Sum.inl_ne_inr ((capFlip_fixed_iff D _).mp he)
  · rw [bridgeJoinFlip_left_new]
    exact Sum.inr_ne_inl
  · rw [bridgeJoinFlip_right]
    intro h
    have he : capFlip E (.inl a) = .inl a := Sum.inr.inj h
    exact Sum.inl_ne_inr ((capFlip_fixed_iff E _).mp he)
  · rw [bridgeJoinFlip_right_new]
    exact Sum.inl_ne_inr

theorem bridgeJoinFace_eq : bridgeJoinFace D E =
    sumCongr (capFace D) (capFace E) *
      @swap (BridgeDart D E) (Classical.decEq _) (.inl (.inr ())) (.inr (.inr ())) := by
  apply Equiv.ext
  intro x
  change (sumCongr (capRotation D) (capRotation E)).symm
    (sumCongr (capFlip D) (capFlip E) (@swap _ (Classical.decEq _) _ _ x)) =
      sumCongr (capFace D) (capFace E) (@swap _ (Classical.decEq _) _ _ x)
  generalize @swap (BridgeDart D E) (Classical.decEq _) (.inl (.inr ())) (.inr (.inr ())) x = y
  cases y <;> rfl

theorem bridgeJoinFace_count :
    cycleCount (bridgeJoinFace D E) + 1 = cycleCount (capFace D) + cycleCount (capFace E) := by
  rw [bridgeJoinFace_eq, cycleCount_mul_comm]
  have h := cycleCount_swap_join (sumCongr (capFace D) (capFace E))
    (.inl (.inr ())) (.inr (.inr ()))
    (sum_not_sameCycle (capFace D) (capFace E) (.inr ()) (.inr ()))
  rw [cycleCount_sum] at h
  exact h

theorem bridgeJoin_euler :
    cycleCount (bridgeJoinRotation D E) + cycleCount (bridgeJoinFace D E) =
      diskEdges D + diskEdges E + 1 + 2 := by
  have hD := cap_euler D
  have hE := cap_euler E
  have hF := bridgeJoinFace_count D E
  rw [bridgeJoinRotation, cycleCount_sum]
  omega

theorem bridgeJoin_volume :
    cycleCount (bridgeJoinFace D E) - 1 = diskVolume D + diskVolume E := by
  have h := bridgeJoinFace_count D E
  rw [cap_face_count, cap_face_count] at h
  omega

theorem bridgeJoin_card :
    Fintype.card (BridgeDart D E) = 2 * (diskEdges D + diskEdges E + 1) := by
  rw [Fintype.card_sum, capDart_card, capDart_card]
  omega

#print axioms bridgeJoin_euler
#print axioms bridgeJoin_volume
end CriticalFK.P73
