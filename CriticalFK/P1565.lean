import CriticalFK.P1190Plan
import CriticalFK.P1589Final
import CriticalFK.P1340Root

/-! P1565: exact localization of an inherited entry. The caller in the map and the caller of `P564.entryCaller` in the
cap are the same caller in the sense of `P1589.Rel`: a label on the rim is the same occurrence, every other label is off
the disk on both sides (`InheritedClear`). `P1589.tree_same` then compares all descendants, point disks included. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1565
open I01 S03 P564 P1190 P1193 P656 P659

variable {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)}

/-- The tape with the entry data written into it still copies the coordinates of the disk. -/
theorem tape_copies {D : EmbeddedDisk (ST1.representative x.1.1)} (A : SideData D)
    (hJ : joinedDisk D.filling.2 = some A.cap) (m : EntryMode) (q v : SeedKey)
    (h : localKeys A.loopsMap A.births q = some v) :
    entryTape A.cap (localizedDiskSeeds x D A.cap) m q = x.2 v := by
  rcases localKeys_cases h with ⟨i, j, rfl, rfl, hl⟩ | ⟨c, a, b, j, hc, rfl, rfl, hb⟩
  · have hl : translatedLoop D A.cap i = some j := hl
    obtain ⟨a, t, u, ha, rfl, -, -⟩ := translatedLoop_some hl
    have hoff := P1291.cap_off hJ ha
    unfold entryTape
    rw [ite_eq_right (fun h => hoff (by simpa using h)), ite_eq_right (by simp)]
    exact P563.localizedDiskSeeds_physical x D A.cap _ _ hoff hl
  · obtain ⟨e, l, rfl, -, -, -, -, -⟩ := birthMap_some hb
    have hb := P1340.birth_get A.number hb
    have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> decide
    unfold entryTape
    rw [ite_eq_right (fun h => hc0 (congrArg Prod.fst h)), ite_eq_right (by simp)]
    rcases hc with rfl | rfl <;> simp [localizedDiskSeeds, hb]

/-- The cap of a disk with positive perimeter, with all identifications. -/
theorem sideData_exists {D : EmbeddedDisk (ST1.representative x.1.1)} (hD : Located D)
    (hi : Function.Injective D.dart) (hp : 0 < D.filling.1) :
    ∃ A : SideData D, joinedDisk D.filling.2 = some A.cap := by
  obtain ⟨J, hJ, hE⟩ := joinedDisk_spec D.filling.2 (P481.CapSphere_of D.filling hp).1
  have hfit : P1118.Fit D := ⟨P1118.located_exact hD, hi⟩
  obtain ⟨φ, hφ⟩ := hfit.names (J := J)
  exact ⟨⟨J, hE, hD, hi, φ, hφ, P1118.exact_loopMatch (D := J.interior) (E := D) rfl
    (P1118.located_exact (cap_located hE)) hfit.exact (P1118.joined_injective J) hi⟩, hJ⟩

/-- Every label of a nonempty rim is an occurrence. -/
theorem targetAt_some (h : d.originalRim ≠ []) (j : ℕ) : ∃ t, d.targetAt x j = some t := by
  have hl : 0 < d.originalRim.length := List.length_pos_iff.2 h
  unfold FanCaller.targetAt cyclicSlot
  rw [dite_eq_left hl]
  exact ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ hl)⟩

/-- The transmitted label of one occurrence. -/
theorem mode_label (hf : d.fresh = false) {m : EntryMode} (hm : ModeFits x d m) {j t : ℕ}
    (ht : d.targetAt x j = some t) :
    m.2.2.1 j = .inr ((d.disk.boundary.idxOf t : ℝ) / d.disk.filling.1) := by
  rw [hm.2.1]
  simp [callerMode, hf, callerNode, ht]

/-- INHERITED LOCALIZATION: `P1190.Gap2`, without hypotheses. -/
theorem Gap2_of : CriticalFK.P1190.Gap2 := by
  intro k x d P m hg hf hp hv hc hm
  obtain ⟨h0, hpos, hrim⟩ := hg.inherited hf
  obtain ⟨A, hA⟩ := sideData_exists hg.located hg.injective hp
  have hm1 : m.1 = false := hm.1.trans hf
  have hu := tape_copies (x := x) A hA m
  have hT := P1589.entry_targetAt A.cap (localizedDiskSeeds x d.disk A.cap)
    (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) hm1
  have hE := P1589.entry_elig A.cap (localizedDiskSeeds x d.disk A.cap)
    (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) hm1
  have he := P1589.entry_eq A.cap (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) hm1
  have hrel : P1589.Rel (A.across _ hu) (!d.disk.blue) d
      (P1589.entryCaller A.cap (entryTape A.cap (localizedDiskSeeds x d.disk A.cap) m) m) := by
    refine P1589.old_rel hu ⟨rfl, h0, hf, hpos⟩ (by rw [he]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun l => ?_)
      (eligible_from_targets hv hc) hE
    obtain ⟨t, ht⟩ := targetAt_some (x := x) (hrim hp) l
    rw [ht]
    refine (congrArg (P1589.LabRel _ _ _ _) (hT l)).mpr ?_
    refine P1589.label_rel hu
      (o := if t ∈ d.disk.boundary then some (d.disk.boundary.idxOf t) else none) ?_ ?_ ?_
    · intro s hs
      split_ifs at hs with hb
      cases hs
      exact ⟨by rw [← boundary_length]; exact List.idxOf_lt_length_iff.2 hb, List.getElem?_idxOf hb⟩
    · intro hs
      split_ifs at hs with hb
      exact fun a ha => hb (hc.2 t (targetAt_mem_rim ht) ⟨a, ha⟩)
    · rw [mode_label hf hm ht]
      split_ifs with hb
      · rfl
      · rw [P661.idx_out _ hb, div_self (by positivity)]
        rfl
  have hgood : P1589.Good x d :=
    ⟨⟨hg.injective, fun t ht => ((hc.1 t).1 ht).2, .inl (h0 ▸ hp)⟩, hg.located⟩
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

#print axioms Gap2_of
end CriticalFK.P1565
