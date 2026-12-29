import CriticalFK.P73FaceRingPlanar

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84 P84.RingData

variable {s l : ℕ} (D : Disk s) (E : Disk l) (k : ℕ) (hk : 0 < k) (hle : k ≤ s+1)
  (w : RingWord k l)

theorem faceRing_volume : cycleCount (faceRing D E k hk hle w).nextP - 1 =
    diskVolume D + diskVolume E + k+l := by
  let G := faceRing D E k hk hle w
  have : Nonempty (Fin (k+l)) := ⟨⟨0, by omega⟩⟩
  have h := G.face_count
  have hb : one G.HasBlue = 1 := one_pos ((word_blue w).mpr hk)
  have hr : one G.HasRed = one (0 < l) := by
    change one (∃ i, w.val i = false) = _
    rw [word_red]
  have hp : G.p = sumCongr (chordFace D k) (dP E) := rfl
  rw [hb, hr, hp, cyc_sum, disk_volume,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hc : cyc (chordFace D k) = diskVolume D + 2 := chordFace_count D k hk hle
  rw [hc] at h
  change cyc G.nextP - 1 = _
  omega

theorem faceRing_loops : lps (faceRing D E k hk hle w).flipP
    (faceRing D E k hk hle w).nextP (Sum.elim (faceOuterCrossed D E) (fun _ => True)) =
      diskLoops D + diskLoops E + 1 := by
  let G := faceRing D E k hk hle w
  have : Nonempty (Fin (k+l)) := ⟨⟨0, by omega⟩⟩
  rw [lps_glue G _ (fun _ _ => trivial) (faceRing_base_uncrossed D E k hk hle w)]
  change lps (sumCongr (chordFlip D) (dA E)) (sumCongr (chordFace D k) (dP E))
    (faceOuterCrossed D E) + 1 = _
  rw [lps_sum]
  change lps (chordFlip D) (chordFace D k) (chordCrossed D) +
    lps (dA E) (dP E) (diskCrossed E) + 1 = _
  rw [chord_loops D k hk hle, disk_loops]

theorem faceRing_realize : ∃ A : PositiveDisk (s+2-k),
    Nonempty (P72.Enc (representative A.2.val) (faceRing D E k hk hle w).flipP
      (faceRing D E k hk hle w).nextP (Sum.elim (faceOuterCrossed D E) (fun _ => True))
        (.inl (faceRoot D E))) := by
  obtain ⟨c, hc⟩ := faceRing_disk D E k hk hle w
  obtain ⟨A, f, hf, hr⟩ := realize_disk hc
  exact ⟨A, ⟨⟨f, hf.flip, hf.face, hf.cross, hr⟩⟩⟩

def faceRingDisk : PositiveDisk (s+2-k) := (faceRing_realize D E k hk hle w).choose

theorem faceRingDisk_enc : Nonempty (P72.Enc (representative (faceRingDisk D E k hk hle w).2.val)
    (faceRing D E k hk hle w).flipP (faceRing D E k hk hle w).nextP
      (Sum.elim (faceOuterCrossed D E) (fun _ => True)) (.inl (faceRoot D E))) :=
  (faceRing_realize D E k hk hle w).choose_spec

theorem faceRingDisk_volume : diskVolume (.inr (faceRingDisk D E k hk hle w)) =
    diskVolume D + diskVolume E + k+l := by
  let e := (faceRingDisk_enc D E k hk hle w).some
  have hf := cycleCount_equiv _ _ e.e e.face
  rw [cycleCount_rotation] at hf
  change Fintype.card (Face _) = _ at hf
  change Fintype.card (Face _) - 1 = _
  rw [hf]
  exact faceRing_volume D E k hk hle w

theorem faceRingDisk_loops : diskLoops (.inr (faceRingDisk D E k hk hle w)) =
    diskLoops D + diskLoops E + 1 := by
  change loopCount _ = _
  rw [enc_loopCount (faceRingDisk_enc D E k hk hle w).some]
  exact faceRing_loops D E k hk hle w

#print axioms faceRingDisk
#print axioms faceRingDisk_volume
#print axioms faceRingDisk_loops
end CriticalFK.P73
