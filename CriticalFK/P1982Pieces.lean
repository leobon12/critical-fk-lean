import CriticalFK.P1982Tape
import CriticalFK.P1982Rel

/-! P1982: the pieces of the chart under the two tapes are related; so the chart is admissible and balanced again, with the same raw key. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1982
open I01 S03 S08 P656 P873 P865 P1920 P564
open P1404 (Soft isFresh diskOf rel_pairwise rel_mem rel_mem')
open P1302 (callers entered readsTarget setTape childStep targetIndex)

theorem frame_active (l : List ℕ) (T : ℕ) (h : 0 < l.length) : (frameAt l 0 T).active = l[0]?.getD 0 := by
  have h1 := Nat.mod_lt T h
  unfold frameAt
  dsimp only
  congr 1
  rw [List.getElem?_rotate (Nat.mod_lt _ h)]
  congr 1
  rw [Nat.zero_add, Nat.mod_add_mod]
  rw [show l.length - T % l.length + T % l.length = l.length by omega, Nat.mod_self]

variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} {u : Seeds}
  {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} (S : Retape c P m (tapeAt M t w) u)

include S

theorem fresh_at {a : S12.Address} (ha : a ∈ callers c) : isFresh (tapeAt M t (w.1, u)) a = isFresh (tapeAt M t w) a :=
  congrArg (fun o : Option (FanCaller (ST1.representative M)) => (o.map (·.fresh)).getD false) (caller_eq S ha)

theorem data_eq {a : S12.Address} (hr : readsTarget c a) : callerData M t a w = callerData M t a (w.1, u) := by
  obtain ⟨d, hd⟩ := caller_some S.whole (reads_mem hr)
  have h1 : mosaicCaller (tapeAt M t (w.1, u)) a = some d := (caller_eq S (reads_mem hr)).trans hd
  unfold callerData
  rw [h1, hd]
  exact congrArg (Prod.mk _) (Prod.ext (S.aim a hr d hd).2.symm (trace_eq S hr).symm)

theorem hard_piece {r : MosaicRequest} (i : ℕ) (hr : readsTarget c r.address) :
    readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m i r =
      conv w (w.1, u) (readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i r) :=
  readMosaicPiece_congr P _ m i r (data_eq S hr)

theorem disk_zero {a : S12.Address} (ha : a ∈ callers c) : diskOf (mosaicState (tapeAt M t (w.1, u)) a 0) = diskOf (mosaicState (tapeAt M t w) a 0) := by
  rw [P1404.state_zero, P1404.state_zero]
  exact congrArg (Option.map (·.disk)) (caller_eq S ha)

/-- Every piece but those of the loose callers is the same for all readers. -/
theorem soft_piece {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hl : r = .terminal r.address .start → readsTarget c r.address ∨ isFresh (tapeAt M t w) r.address = true) :
    Soft (u := w) (v := (w.1, u)) (readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i r)
      (readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m i r) := by
  have ha : r.address ∈ callers c := P1971.request_caller hi
  have hf := fresh_at S ha
  by_cases hr : readsTarget c r.address
  · have := Soft.hard (u := w) (v := (w.1, u)) (readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i r)
      (by rw [request_eq]; exact hf)
    rwa [← hard_piece S i hr] at this
  by_cases hs : r = .terminal r.address .start
  · have hb := (hl hs).resolve_left hr
    have hd := disk_zero S ha
    generalize r.address = a at hs hb hd hf
    subst hs
    exact Soft.start a .start 0 _ _ [] 0 0 _ _ hd hd hb (hf.trans hb)
  · by_cases hc : ∃ s v, r = .central s v
    · obtain ⟨s, v, rfl⟩ := hc
      have hd := disk_zero S (a := []) ha
      obtain ⟨d, h1⟩ := caller_some S.whole (a := []) ha
      have h3 : isFresh (tapeAt M t w) [] = true := by
        obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h1
        unfold isFresh; rw [h1, ← Option.some.inj h]; rfl
      exact .central s v 0 _ _ _ _ _ _ _ hd hd h3 (hf.trans h3)
    · exact absurd ⟨r, List.mem_of_getElem? hi, rfl, hs, fun s v h => hc ⟨s, v, h⟩⟩ hr

/-- The state at the start of a loose caller. -/
theorem loose_start {a : S12.Address} (ha : a ∈ callers c) (hb : isFresh (tapeAt M t w) a ≠ true) :
    ∃ z z' : PeelState (ST1.representative M), mosaicState (tapeAt M t w) a 0 = some z ∧ mosaicState (tapeAt M t (w.1, u)) a 0 = some z' ∧
      z'.disk = z.disk ∧ z'.frame.active = z.frame.active := by
  obtain ⟨d, hd⟩ := caller_some S.whole ha
  have hd' : mosaicCaller (tapeAt M t (w.1, u)) a = some d := (caller_eq S ha).trans hd
  have hp := size_pos S.whole ha hd
  have h0 : d.sourceIndex = 0 := by
    have hf : d.fresh ≠ true := fun h => hb ((freshAt_eq hd).trans h)
    rcases P1311.address_cases a with rfl | rfl | ⟨n, s, rfl⟩
    · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
      exact absurd (by rw [← Option.some.inj h]; rfl) hf
    · obtain ⟨pair, -, h⟩ := Option.bind_eq_some_iff.mp hd
      exact absurd (by rw [← Option.some.inj h]; rfl) hf
    · obtain ⟨d', l, e, -, -, -, h6⟩ := P1596.child_exists hd
      rcases P1595.detached_cases (x := (tapeAt M t w).2.1) d' e with ⟨b, h⟩ | h
      · exact absurd (by rw [h6, h]; rfl) hf
      · rw [h6, h]
  refine ⟨_, _, P874.requestState_zero hd, P874.requestState_zero hd', rfl, ?_⟩
  have hl : 0 < d.disk.boundary.length := by rw [boundary_length]; exact hp
  change (frameAt d.disk.boundary d.sourceIndex _).active = (frameAt d.disk.boundary d.sourceIndex _).active
  rw [h0, frame_active _ _ hl, frame_active _ _ hl]

theorem rel_piece {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) :
    Rel (u := w) (v := (w.1, u)) (readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i r)
      (readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m i r) := by
  by_cases hl : r = .terminal r.address .start → readsTarget c r.address ∨ isFresh (tapeAt M t w) r.address = true
  · exact .soft (soft_piece S hi hl)
  · push Not at hl
    obtain ⟨hs, -, hb⟩ := hl
    have ha : r.address ∈ callers c := P1971.request_caller hi
    have hf := fresh_at S ha
    obtain ⟨z, z', h1, h2, h3, h4⟩ := loose_start S ha hb
    generalize r.address = a at hs hb hf h1 h2
    subst hs
    have e1 : readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i (.terminal a .start) =
        ⟨.terminal a .start, 0, 0, some z, some z, [], 0, 0⟩ := by
      rw [← h1]; rfl
    have e2 : readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m i (.terminal a .start) =
        ⟨.terminal a .start, 0, 0, some z', some z', [], 0, 0⟩ := by
      rw [← h2]; rfl
    rw [e1, e2]
    exact .loose a z z' h3 h4 hf

theorem all_rel : List.Forall₂ (Rel (u := w) (v := (w.1, u))) (finiteMosaicPieces (tapeAt M t w) P c.key.requests m)
    (finiteMosaicPieces (tapeAt M t (w.1, u)) P c.key.requests m) := by
  unfold finiteMosaicPieces
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨r, i⟩ hr
  exact rel_piece S (List.mem_zipIdx_iff_getElem?.1 hr)

theorem fresh_seed {a : S12.Address} (hr : MosaicRequest.fresh a ∈ mosaicRequests c.key.requests) {d}
    (hd : mosaicCaller (tapeAt M t w) a = some d) :
    mosaicCaller (tapeAt M t (w.1, u)) a = some d ∧ sourceSeed u d.disk.key = sourceSeed w.2 d.disk.key := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  exact ⟨(caller_eq S (P1971.request_caller hi)).trans hd, source S _⟩

theorem schedule_new : (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).schedule = (finiteMosaic (tapeAt M t w) P c.key.requests m).schedule := by
  change List.map (fun q : MosaicPiece (tapeAt M t (w.1, u)) × ℕ => q.1.instruction P m q.2) (List.zipIdx _) =
    List.map (fun q : MosaicPiece (tapeAt M t w) × ℕ => q.1.instruction P m q.2) (List.zipIdx _)
  refine List.ext_getElem? fun i => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_zipIdx]
  rcases P1404.rel_get (all_rel S) i with ⟨h1, h2⟩ | ⟨p, p', h1, h2, hp⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]
    refine congrArg some (hp.instruction _ fun a ha => ?_)
    have h4 := P1115.piece_request (List.mem_of_getElem? h1)
    rw [ha] at h4
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h4
    obtain ⟨d, hd⟩ := caller_some S.whole (P1971.request_caller hi)
    exact ⟨d, hd, fresh_seed S h4 hd⟩

theorem admissible_new : finiteMosaicAdmissible (tapeAt M t (w.1, u)) P c.key.requests m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨d1, d2, d3⟩, h10⟩ := S.whole.1.1
  have R := all_rel S
  have hs := schedule_new S
  have hp : (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).predecessor = (finiteMosaic (tapeAt M t w) P c.key.requests m).predecessor :=
    funext fun i => rel_pred R i
  refine ⟨h1, fun p' hp' => ?_, rel_pairwise (fun a b => a.separate b) R h3, ?_, ?_, ?_, ?_, h8, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    refine hs.valid (fun s hs => valid_time S hs) (fun a ha d hd => ?_) (h2 p hp)
    have := P1115.piece_request hp
    rw [ha] at this
    exact fresh_seed S this hd
  · refine eq_univ_of_forall fun y => ?_
    have hy : y ∈ ⋃ p ∈ finiteMosaicPieces (tapeAt M t w) P c.key.requests m, p.cell := h4 ▸ mem_univ y
    obtain ⟨p, hm, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨p', hm', hs⟩ := rel_mem' R hm
    exact mem_iUnion₂.2 ⟨p', hm', hs.cell.symm ▸ hy⟩
  · unfold S12.Mosaic.Interior; rw [hs]; exact h5
  · unfold S12.Mosaic.Ordered; rw [hs, hp]; exact h6
  · revert h7; unfold S12.Mosaic.NoTerminalReuse; rw [hs]; exact id
  · exact rel_pairwise (fun a b h => by rw [a.owned, b.owned]; exact h) R d1
  · intro p' hp' a s hr
    obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    obtain ⟨z, hz, hz'⟩ := d2 p hp a s (hs.request.symm.trans hr)
    have h3 := hs.after
    rw [hz] at h3
    obtain ⟨z', h4, h5⟩ := Option.map_eq_some_iff.1 h3
    exact ⟨z', h4, by rw [h5]; exact hz'⟩
  · exact rel_pairwise (fun a b => a.apart b) R d3
  · intro r hr s hs i hi j hj d e hd he hk
    have a1 := P1971.prefix_caller (blue_used S.whole) hr i
    have a2 := P1971.prefix_caller (blue_used S.whole) hs j
    exact h10 r hr s hs i hi j hj d e ((caller_eq S a1).symm.trans hd) ((caller_eq S a2).symm.trans he) hk

theorem balanced_new : H22.Balanced c P (tapeAt M t (w.1, u)) m := by
  obtain ⟨⟨h3, h4, h5, -⟩, ⟨h6, h7⟩, h8, h9⟩ := S.whole.2
  have R := all_rel S
  suffices h : P1300.SidesBalanced c P (tapeAt M t (w.1, u)) m ∧ P1300.NoGap (finiteMosaicPieces (tapeAt M t (w.1, u)) P c.key.requests m) ∧
      P1751.Closed c P m (tapeAt M t (w.1, u)) ∧ H22.Tight (P1751.piecesOf c P m (tapeAt M t (w.1, u))) from
    ⟨⟨h.1, h4, h.2.1, h.2.2.1, h.2.2.2, h9⟩, h.2.2.1, h.2.2.2, h9⟩
  refine ⟨?_, ?_, ⟨h6, ?_⟩, ?_⟩
  · intro p' hp' e he s runs hr
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    exact h3 p hp e (h.events ▸ he) s runs hr
  · intro p' hp' h0
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.first] at h0
    obtain ⟨q, hq, e1, e2, e3⟩ := h5 p hp h0
    obtain ⟨q', hq', g⟩ := rel_mem' R hq
    exact ⟨q', hq', by rw [g.request, h.request]; exact e1, by rw [g.request]; exact e2, by rw [g.last, h.first]; exact e3⟩
  · intro p' hp' hj
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.request] at hj ⊢
    rw [h.first]
    have := h7 p hp hj
    rwa [← entered_eq S] at this
  · intro p' hp' hj
    obtain ⟨p, hp, h⟩ := rel_mem R hp'
    rw [h.request] at hj
    obtain ⟨q, hq, e1, e2⟩ := h8 p hp hj
    obtain ⟨q', hq', g⟩ := rel_mem' R hq
    exact ⟨q', hq', by rw [g.request, h.request]; exact e1, by rw [g.last, h.first]; exact e2⟩

end CriticalFK.P1982
