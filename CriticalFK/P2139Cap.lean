import CriticalFK.P2139At
import CriticalFK.P1564
import CriticalFK.P1566
import CriticalFK.P1567Clear

/-! P2139: a caller which enters a disk and the caller of `P564.entryCaller` in the cap of this disk are related (the two relations inside of
`P1564.Gap1_of` and `P1565.Gap2_of`), so the cap shows the same balls. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2139
open I01 S03 P564 P1190 P656 P659 P2046

variable {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)}

/-- The mode m is written into the tape of the cap. -/
abbrev modeTape (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)} (A : SideData D) (m : EntryMode) : Seeds :=
  entryTape A.cap (localizedDiskSeeds x D A.cap) m

theorem fresh_entry (A : SideData d.disk) (hA : joinedDisk d.disk.filling.2 = some A.cap) {m : EntryMode} (hg : EntryGeometry x d)
    (hf : d.fresh = true) (hp : 0 < d.disk.filling.1) (hm : ModeFits x d m) :
    P1589.Rel (A.across _ (P1565.tape_copies (x := x) A hA m)) (!d.disk.blue) d (P564.entryCaller A.cap (modeTape x A m) m) ∧ P1589.Good x d := by
  have hm1 : m.1 = true := hm.1.trans hf
  have hsign := hm.2.2 hf
  have hu := P1565.tape_copies (x := x) A hA m
  have hrel : P1589.Rel (A.across _ hu) (!d.disk.blue) (freshCaller x d.disk d.positive)
      (P1589.entryCaller A.cap (modeTape x A m) m) := by
    rw [P1589.entryCaller_fresh A.cap _ hm1 (b := d.positive) (by rw [hsign])]
    refine P1589.fresh_child hu d.positive fun hpos => ?_
    refine Eq.trans ?_ (P1589.cap_direction hA hp (localizedDiskSeeds x d.disk A.cap) m).symm
    rw [hsign]
    simp [callerDirection, hpos]
  rw [← hg.fresh hf] at hrel
  refine ⟨hrel, ?_, hg.located⟩
  rw [hg.fresh hf]
  exact fresh_valid (x := x) d.disk hg.injective d.positive

theorem old_entry (A : SideData d.disk) (hA : joinedDisk d.disk.filling.2 = some A.cap) {m : EntryMode} (hg : EntryGeometry x d)
    (hf : d.fresh = false) (hp : 0 < d.disk.filling.1) (hv : P1190.Visits x.2) (hc : InheritedClear d) (hm : ModeFits x d m) :
    P1589.Rel (A.across _ (P1565.tape_copies (x := x) A hA m)) (!d.disk.blue) d (P564.entryCaller A.cap (modeTape x A m) m) ∧ P1589.Good x d := by
  obtain ⟨h0, hpos, hrim⟩ := hg.inherited hf
  have hm1 : m.1 = false := hm.1.trans hf
  have hu := P1565.tape_copies (x := x) A hA m
  have hT := P1589.entry_targetAt A.cap (localizedDiskSeeds x d.disk A.cap) (modeTape x A m) hm1
  have hE := P1589.entry_elig A.cap (localizedDiskSeeds x d.disk A.cap) (modeTape x A m) hm1
  have he := P1589.entry_eq A.cap (modeTape x A m) hm1
  have hrel : P1589.Rel (A.across _ hu) (!d.disk.blue) d (P1589.entryCaller A.cap (modeTape x A m) m) := by
    refine P1589.old_rel hu ⟨rfl, h0, hf, hpos⟩ (by rw [he]; exact ⟨rfl, rfl, rfl, rfl⟩) (fun l => ?_)
      (eligible_from_targets hv hc) hE
    obtain ⟨t, ht⟩ := P1565.targetAt_some (x := x) (hrim hp) l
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
    · rw [P1565.mode_label hf hm ht]
      split_ifs with hb
      · rfl
      · rw [P661.idx_out _ hb, div_self (by positivity)]
        rfl
  exact ⟨hrel, ⟨hg.injective, fun t ht => ((hc.1 t).1 ht).2, .inl (h0 ▸ hp)⟩, hg.located⟩

/-- **The cap shows the same balls**, for one caller. -/
theorem copies_of (hg : EntryGeometry x d) (hv : P1190.Visits x.2) (hc : d.fresh = false → InheritedClear d) (hp : 0 < d.disk.filling.1)
    {J : JoinedDisk d.disk.filling.1 d.disk.filling.2} (hJ : joinedDisk d.disk.filling.2 = some J) (h : Table) (α B) :
    CapGives J (localizedDiskSeeds x d.disk J) (callerMode x d) h (J.interior.dart α) B ↔ Gives x h d (d.disk.dart α) B := by
  obtain ⟨A, hA⟩ := P1565.sideData_exists hg.located hg.injective hp
  obtain rfl : A.cap = J := Option.some.inj (hA.symm.trans hJ)
  have hm : ModeFits x d (callerMode x d) := callerMode_fits
  obtain ⟨hr, hG⟩ : P1589.Rel (A.across _ (P1565.tape_copies (x := x) A hA (callerMode x d))) (!d.disk.blue) d
      (P564.entryCaller A.cap (modeTape x A (callerMode x d)) (callerMode x d)) ∧ P1589.Good x d := by
    cases hf : d.fresh with
    | true => exact fresh_entry A hA hg hf hp hm
    | false => exact old_entry A hA hg hf hp hv (hc hf) hm
  refine exists_congr fun n => (at_iff (fair_cap A _) (A.marked _ _) h n hr hG (P1589.entry_good hA hp _ _) [] ⟨α, rfl, rfl⟩ B).symm

/-! ### Entries of a block -/

variable {x : PalmSample} {c : FiniteChartCode} {b : Fin c.blocks} {P : ℝ} {m : MosaicMarks}

/-- Every entry of a block is a birth, or it keeps an old rim whose slots are all eligible. -/
theorem block_entry (hx : x.2.2.2 = false) (hr : c.Realized x P m) {i : ℕ} {d} (hd : blockEntry c b x P m i = some d)
    (hp0 : 0 < d.disk.filling.1) : EntryGeometry x.2.1 d ∧ (d.fresh = false → InheritedClear d) := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd
    simp only [Bool.false_eq_true, ite_false] at hd
    obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨-, hret⟩ := P1118.terminal_group hr (P1118.layout_terminal (List.mem_of_getElem? ht))
    obtain ⟨q, j, hq, hpq⟩ := P1295.read_shape hp
    unfold retainedTerminal at hret
    rw [hq] at hret
    cases q <;> try cases hret
    rename_i a t'
    refine ⟨(P1566.terminal_geometry hx hpq hd).1, fun hf => ?_⟩
    refine (P1567.terminal_safe hpq ?_ hd).2
    unfold terminalEntry at hd
    obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
    refine ⟨z, hz, ?_⟩
    have hDz : D.filling.1 = z.disk.filling.1 := by
      split_ifs at hD
      · exact hD ▸ rfl
      · exact hD ▸ P966.reroot_degree _ _
    split_ifs at hd with h0
    · obtain rfl := Option.some.inj hd
      rw [h0.2] at hf; cases hf
    · obtain rfl := Option.some.inj hd
      exact hDz ▸ hp0
  · rw [hrr] at hd
    simp only [ite_true] at hd
    obtain ⟨s, hs, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨-, j, a, t, u, -, hpq⟩ := P1118.sweep_piece hp
    exact ⟨P1566.sweep_geometry hx hpq hd, fun _ => P1567.sweep_clear hpq hd⟩

end CriticalFK.P2139
