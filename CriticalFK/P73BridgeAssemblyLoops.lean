import CriticalFK.P73LoopTransport

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {p q : ℕ} (D : Disk p) (E : Disk q)

theorem bridgeJoinFace_crossed_cycle (x y : BridgeDart D E) (hx : bridgeJoinCrossed D E x) :
    (bridgeJoinFace D E).SameCycle x y ↔ Perm.SameCycle (sumCongr (capFace D) (capFace E)) x y := by
  rw [bridgeJoinFace_joined]
  rcases x with x | x
  · have hn := crossed_not_root (capFace D) (capCrossed D) (.inr ()) x
      (capFace_root_crossed D) ((bridgeJoinCrossed_left D E x).mp hx)
    rw [joinedPerm_other_left _ _ _ _ _ hn]
    rcases y with y | y
    · simp only [Sum.inl.injEq, exists_eq_left', sum_sameCycle_left]
    · simp only [Sum.inr_ne_inl, false_and, exists_false]
      exact (iff_false_intro (sum_not_sameCycle _ _ x y)).symm
  · have hn := crossed_not_root (capFace E) (capCrossed E) (.inr ()) x
      (capFace_root_crossed E) ((bridgeJoinCrossed_right D E x).mp hx)
    rw [joinedPerm_other_right _ _ _ _ _ hn]
    rcases y with y | y
    · simp only [Sum.inl_ne_inr, false_and, exists_false]
      exact (iff_false_intro (fun h => sum_not_sameCycle _ _ y x h.symm)).symm
    · simp only [Sum.inr.injEq, exists_eq_left', sum_sameCycle_right]

theorem bridgeJoinFlip_crossed (x : BridgeDart D E) (hx : bridgeJoinCrossed D E x) :
    bridgeJoinFlip D E x = sumCongr (capFlip D) (capFlip E) x := by
  rcases x with (x | u) | (x | u)
  · exact bridgeJoinFlip_left D E x
  · exact hx.elim
  · exact bridgeJoinFlip_right D E x
  · exact hx.elim

theorem bridgeJoin_loops : P84.lps (bridgeJoinFlip D E) (bridgeJoinFace D E)
    (bridgeJoinCrossed D E) = diskLoops D + diskLoops E := by
  have he : P84.lps (bridgeJoinFlip D E) (bridgeJoinFace D E) (bridgeJoinCrossed D E) =
      P84.lps (sumCongr (capFlip D) (capFlip E)) (sumCongr (capFace D) (capFace E))
        (bridgeJoinCrossed D E) := by
    apply Nat.card_congr
    apply Quot.congr (Equiv.refl _)
    intro x y
    exact or_congr (bridgeJoinFace_crossed_cycle D E x.val y.val x.property)
      (by change bridgeJoinFlip D E x.val = y.val ↔ _; rw [bridgeJoinFlip_crossed D E _ x.property]; rfl)
  rw [he, P84.lps_sum]
  have hPL : (fun a => bridgeJoinCrossed D E (.inl a)) = capCrossed D :=
    funext (fun a => propext (bridgeJoinCrossed_left D E a))
  have hPR : (fun a => bridgeJoinCrossed D E (.inr a)) = capCrossed E :=
    funext (fun a => propext (bridgeJoinCrossed_right D E a))
  rw [hPL, hPR, cap_loops, cap_loops]

theorem bridgeJoinDisk_loops : diskLoops (bridgeJoinDisk D E) = diskLoops D + diskLoops E := by
  unfold bridgeJoinDisk
  rw [diskOfDecorated_loops, enc_loopCount (bridgeJoin_realize D E).choose_spec.some]
  exact bridgeJoin_loops D E

#print axioms bridgeJoinDisk_loops
end CriticalFK.P73
