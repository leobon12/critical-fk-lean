import CriticalFK.P1565

/-! P1564: exact localization of a fresh entry. The fresh caller in the map and the fresh caller of the cap, with the
localized tape and the coin of the cap loop written into it, are the same caller in the sense of `P1589.Rel`;
`P1589.tree_same` compares all descendants, point disks included. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1564
open I01 S03 P564 P1190 P656 P659

/-- FRESH LOCALIZATION: `P1190.Gap1`, without hypotheses. -/
theorem Gap1_of : CriticalFK.P1190.Gap1 := by
  intro k x d P m hg hf hp hm
  obtain ⟨A, hA⟩ := P1565.sideData_exists hg.located hg.injective hp
  have hm1 : m.1 = true := hm.1.trans hf
  have hsign := hm.2.2 hf
  have hu := P1565.tape_copies (x := x) A hA m
  have hrel : P1589.Rel (A.across _ hu) (!d.disk.blue) (freshCaller x d.disk d.positive)
      (P1589.entryCaller A.cap (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) m) := by
    rw [P1589.entryCaller_fresh A.cap _ hm1 (b := d.positive) (by rw [hsign])]
    refine P1589.fresh_child hu d.positive fun hpos => ?_
    refine Eq.trans ?_ (P1589.cap_direction hA hp (localizedDiskSeeds x d.disk A.cap) m).symm
    rw [hsign]
    simp [callerDirection, hpos]
  rw [← hg.fresh hf] at hrel
  have hgood : P1589.Good x d := by
    refine ⟨?_, hg.located⟩
    rw [hg.fresh hf]
    exact fresh_valid (x := x) d.disk hg.injective d.positive
  have htape : localTape x d = localizedDiskSeeds x d.disk A.cap := by
    unfold localTape; rw [hA]
  have htree : entryTree P d.disk.filling (localTape x d) m =
      callerTree (A.cap.sample, entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m)
        (P1589.entryCaller A.cap (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) m) P (pairAreaUnit P) := by
    rw [htape]
    exact P1589.entryTree_some hA P _ m
  rw [htree]
  funext a
  exact P1589.tree_same (A.marked _ hu) hrel hgood (P1589.entry_good hA hp _ m) P _ a

#print axioms Gap1_of
end CriticalFK.P1564
