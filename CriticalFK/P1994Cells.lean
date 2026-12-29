import CriticalFK.P1374Cells
import CriticalFK.P1118Block
import CriticalFK.P1340Entry
import CriticalFK.P1159Axes
import CriticalFK.P1785Start
import CriticalFK.P598Reading

/-! P1994: the whole pieces of a block, and all callers below its entries, lie in the cells of the retained pieces of the block
(one realized chart, no limit). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1994
open I01 S03 S08

section disk
variable {n : ℕ+} {M : ST1.Decorated n}

/-- Another root does not make the cell larger. -/
theorem reroot_cell {D : EmbeddedDisk M} (hD : P872.Exact D) (i : ℕ) : (D.rerootAt i).cell ⊆ D.cell := by
  have h0 := P1785.rerootAt_dart D i
  have h1 := P1785.rerootAt_per D i
  have h2 : (D.rerootAt i).anchor = D.anchor ∧ (D.rerootAt i).blue = D.blue := by
    unfold EmbeddedDisk.rerootAt; split_ifs <;> exact ⟨rfl, rfl⟩
  rintro y ((hy | hy) | ⟨hz, hy⟩)
  · obtain ⟨t, ⟨a, -, u, hu, hut⟩, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨a', ha'⟩ := h0 a
    have hu' : D.dart a' = .inl u := ha'.symm.trans hu
    exact P872.mem_flags hu' ((hD.2.1 a').2 ⟨u, hu'⟩) hut.symm hy
  · obtain ⟨a, hy⟩ := mem_iUnion.1 hy
    obtain ⟨a', ha'⟩ := h0 a
    rw [ha'] at hy
    exact P872.mem_edge a' hy
  · rw [h2.1, h2.2] at hy
    exact Or.inr ⟨h1 ▸ hz, hy⟩
end disk

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The cells of the callers below a caller. -/
theorem descend_cell {c d : FanCaller (ST1.representative x.2.1.1.1)} (hc : P872.Exact c.disk) {a : S12.Address}
    (h : descendCaller x.2.1 c a = some d) : d.disk.cell ⊆ c.disk.cell :=
  (P1374.descend_keep (Q := fun D => P872.Exact D ∧ D.cell ⊆ c.disk.cell) (fun _ _ hz ha =>
    ⟨⟨(P872.exact_event hz.1 ha).1, (P1374.event_cells hz.1 ha).1.trans hz.2⟩,
      ⟨(P872.exact_event hz.1 ha).2, (P1374.event_cells hz.1 ha).2.trans hz.2⟩⟩) a ⟨hc, subset_rfl⟩ h).2

theorem sweep_cell {p : MosaicPiece x} {a t u} (hr : p.request = .sweep a t u) {k : ℕ} {e} (he : p.events[k]? = some e) :
    e.child.cell ⊆ p.cell := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 he
  intro y hy
  unfold MosaicPiece.cell
  rw [hr]
  exact mem_iUnion.2 ⟨⟨k, hk⟩, Or.inl hy⟩

theorem terminal_cell {h j : ℕ} {p : MosaicPiece x} {a t} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hr : p.request = .terminal a t) {D} (hD : p.terminalCell = some D) : P872.Exact D ∧ D.cell ⊆ p.cell := by
  refine ⟨(P1118.terminal_darts hp hr hD).1.exact, ?_⟩
  obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
  have hc : p.cell = z.disk.cell := by unfold MosaicPiece.cell; rw [hr, hz]; rfl
  have hs : ∃ l, mosaicState x a l = some z := by
    rw [P1118.piece_get hp, hr] at hz; exact ⟨_, hz⟩
  obtain ⟨l, hs⟩ := hs
  rw [hc]
  split_ifs at hD
  · subst hD; exact subset_rfl
  · subst hD; exact reroot_cell (P1118.state_fit hs).exact _

/-- The entry of a terminal lies in the cell of the terminal. -/
theorem terminalEntry_cell {h j : ℕ} {p : MosaicPiece x} {a t} (hp : (finiteMosaicPieces x P h m)[j]? = some p)
    (hr : p.request = .terminal a t) {d} (hd : terminalEntry x p = some d) : P872.Exact d.disk ∧ d.disk.cell ⊆ p.cell := by
  unfold terminalEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have h1 := terminal_cell hp hr hD
  split_ifs at hd with h0
  · obtain rfl := Option.some.inj hd
    have he : c.disk = D := by
      obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
      rw [ite_eq_left ⟨h0.1, by rw [hc]; exact h0.2⟩] at hD
      have h2 : p.after = mosaicState x p.request.address p.last := by
        rw [P1118.piece_get hp, hr]; rfl
      rw [h2, h0.1, P874.requestState_zero hc] at hz
      rw [← hD, ← Option.some.inj hz]; rfl
    rw [he]; exact h1
  · obtain rfl := Option.some.inj hd
    exact h1

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- A retained sweep belongs to the group of its block. -/
theorem sweep_group (hx : c.Realized x P m) {s : ℕ} (h : SlotRowQuery.left s ∈ c.rows[b]) :
    ∃ i ∈ c.groups.getD b.val [], ∃ r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.isSweep = true ∧
      s = sweepRank (mosaicRequests c.key.requests) i := by
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he : c.rows[b] = ((c.groups[b.val]).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs
  rw [he, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp h
    refine ⟨j, by rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb], ?_⟩
    unfold pieceRows at h
    split at h
    · rename_i r hr
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · split_ifs at h <;> simp at h
      · split_ifs at h with ht
        · exact ⟨r, hr, ht, by simpa using h⟩
        · simp at h
      · split_ifs at h <;> simp at h
    · simp at h
  · obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, _, h⟩ := List.mem_flatMap.mp h
    simp at h

/-- The cell of a piece of the group lies in the region of the block. -/
theorem group_cell {i : ℕ} (hi : i ∈ c.groups.getD b.val []) {p : MosaicPiece x}
    (hp : (finiteMosaicPieces x P c.key.requests m)[i]? = some p) : p.cell ∪ p.star ⊆ blockRegion c b x P m := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  have h : blockPiece c b x P m k = some p := by
    simp only [blockPiece, List.getElem?_eq_getElem hk]; exact hp
  intro y hy
  exact mem_iUnion.2 ⟨k, by rw [h]; exact hy⟩

/-- Every entry of a block lies in the region of the block. -/
theorem entry_cell (hx : c.Realized x P m) {i : ℕ} {d} (hd : blockEntry c b x P m i = some d) :
    P872.Exact d.disk ∧ d.disk.cell ⊆ blockRegion c b x P m := by
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  split_ifs at hd with h0
  · obtain ⟨s, hs, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨i', hi', r, hr, hr', hs'⟩ := sweep_group hx (P1118.layout_sweep (List.mem_of_getElem? hs))
    rw [hs', P1159.sweep_piece hr hr'] at hp
    obtain rfl := Option.some.inj hp
    unfold sweepEntry at hd
    obtain ⟨ca, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    rw [P505.detachedCaller_disk]
    obtain ⟨a, t, u, rfl⟩ : ∃ a t u, r = .sweep a t u := by cases r <;> first | exact ⟨_, _, _, rfl⟩ | cases hr'
    have hq : (readMosaicPiece x P (mosaicRequests c.key.requests) m i' (.sweep a t u)).request = .sweep a t u :=
      P562.readMosaicPiece_request ..
    refine ⟨?_, (sweep_cell hq he).trans (subset_union_left.trans (group_cell hi' (P1159.piece_at hr)))⟩
    have h3 := P1118.sweep_event rfl he
    obtain ⟨z, -, h4, h5, -⟩ := P872.step_data (show mosaicCaller x a = some ca from hc) h3
    exact (P872.exact_event h5 h4).1
  · obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨p, hp, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨⟨g, hg, htg⟩, h1⟩ := P1118.terminal_group hx (P1118.layout_terminal (List.mem_of_getElem? ht))
    have hr : ∃ a u, p.request = .terminal a u := by
      obtain ⟨q, j, hq, rfl⟩ := P1295.read_shape hp
      unfold retainedTerminal at h1
      rw [hq] at h1
      cases q <;> try cases h1
      exact ⟨_, _, P562.readMosaicPiece_request ..⟩
    obtain ⟨a, u, hr⟩ := hr
    have h2 := terminalEntry_cell hp hr hd
    exact ⟨h2.1, h2.2.trans (subset_union_left.trans (group_cell (by rw [List.getD_eq_getElem?_getD, hg]; exact htg) hp))⟩

/-- The part from 0 to 1 is not larger than the piece. -/
theorem part_whole {p : MosaicPiece x} {q : MosaicRequests} (h : p.Valid P q m) : p.part 0 1 ⊆ p.cell := by
  have h := h.2.2.2
  have key : ∀ (r : MosaicRequest) (lo hi : ℕ), p.request = r → lo = 0 → hi = p.events.length →
      ({ p with request := r, before := p.eventBefore lo, events := (p.events.drop lo).take (hi - lo) } : MosaicPiece x) = p := by
    rintro _ _ _ rfl rfl rfl
    obtain ⟨q, i, j, z, w, l, s, e⟩ := p
    simp [MosaicPiece.eventBefore]
  cases hr : p.request with
  | sweep a t u =>
    unfold MosaicPiece.part
    rw [hr]
    refine (congrArg MosaicPiece.cell (key _ _ _ hr ?_ ?_)).subset <;> simp
  | chunk =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr] at h ⊢
    have h : p.outerStart ≤ p.outerStop := h.2.2.2.2.2.2.2.1.le
    simp only [Rat.cast_zero, zero_mul, Nat.floor_zero, Rat.cast_one, one_mul, Nat.floor_natCast, add_zero]
    rw [Nat.add_sub_cancel' h]
  | face =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr]
    simp
  | central =>
    unfold MosaicPiece.part MosaicPiece.cell
    rw [hr] at h ⊢
    have h : p.outerStart ≤ p.outerStop := h.2.2.2.2.2.2.1.le
    simp only [Rat.cast_zero, zero_mul, Nat.floor_zero, Rat.cast_one, one_mul, Nat.floor_natCast, add_zero]
    rw [Nat.add_sub_cancel' h]
  | _ => unfold MosaicPiece.part; rw [hr]

/-- **Whole pieces and callers below the entries lie in the region of the block.** -/
theorem whole_region (hx : c.Realized x P m) {r : ℕ} (hr : P598.wholePart r) :
    refinedCell c b x P m (refineCode r) ⊆ blockRegion c b x P m := by
  unfold P598.wholePart at hr
  rcases h : refineCode r with ⟨i, a⟩ | ⟨k, s, t⟩
  · cases h1 : blockEntry c b x P m i with
    | none => simp [refinedCell, cutEntry, h1]
    | some d =>
      obtain ⟨h2, h3⟩ := entry_cell hx h1
      cases h4 : descendCaller x.2.1 d a with
      | none => simp [refinedCell, cutEntry, h1, h4]
      | some d' =>
        simp only [refinedCell, cutEntry, h1, Option.bind_some, h4, Option.map_some, Option.getD_some]
        exact (descend_cell h2 h4).trans h3
  · rw [h] at hr
    obtain ⟨rfl, rfl⟩ := hr
    cases h1 : blockPiece c b x P m k with
    | none => simp [refinedCell, h1]
    | some p =>
      simp only [refinedCell, h1, Option.map_some, Option.getD_some]
      have h2 : p ∈ finiteMosaicPieces x P c.key.requests m := by
        obtain ⟨i, -, h2⟩ := Option.bind_eq_some_iff.1 h1
        exact List.mem_of_getElem? h2
      exact (part_whole (hx.1.2.1 p h2)).trans fun y hy => mem_iUnion.2 ⟨k, by rw [h1]; exact Or.inl hy⟩

end CriticalFK.P1994
#print axioms CriticalFK.P1994.whole_region
