import CriticalFK.P2127Disk
import CriticalFK.P2051Rows
import CriticalFK.P1291Entry
import CriticalFK.P1619Disk
import CriticalFK.P1159Sweep
import CriticalFK.K14Blue

/-! P2127: the terminal disk of a scene. Two scenes with the same data show the same filling and the same colour at a terminal piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2127
open I01 S03 P656 P659 P1856 P2051

/-- The piece number k of the scene is a terminal, and D is its disk, rooted as in the raw block. -/
structure Term (S : Scene) (k : ℕ) (D : EmbeddedDisk S.map) : Prop where
  piece : ∃ p a t, S.piece k = some p ∧ p.request = .terminal a t ∧ p.terminalCell = some D ∧ request S k = some (.terminal a t)
  loc : Located D
  inj : Function.Injective D.dart

theorem state_blue {x : PalmSample} {a : S12.Address} {i : ℕ} {z} (h : mosaicState x a i = some z) : z.disk.blue = addressBlue a := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state h
  rw [← P595.mosaic_blue hc]
  rw [P874.requestState_eq hc] at h
  unfold P874.stateAt at h
  split_ifs at h
  · cases h; rfl
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [P874.requestTrace_eq hc] at he
    have he := List.mem_of_getElem? he
    unfold callerTrace at he
    split at he
    · simp at he
    · exact P595.after_blue x.2.1 _ _ e he

/-- The terminal disk. -/
theorem term_disk {S : Scene} (hF : S.Fit) (hb : S.real.sample.2.2.2 = false) (hP : Plain S) {k : ℕ} {a t} (h : request S k = some (.terminal a t)) :
    ∃ D : EmbeddedDisk S.map, Term S k D ∧ D.blue = addressBlue a := by
  obtain ⟨-, p, D₀, -, hp, hD₀, -⟩ := term_of hF hP h
  obtain ⟨D, hD, -⟩ := Option.map_eq_some_iff.1 hD₀
  obtain ⟨i, hi, hr⟩ := Option.bind_eq_some_iff.1 h
  have e : p = readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.terminal a t) := by
    obtain ⟨i', hi', hp'⟩ := Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k]?).bind _ = some p from hp)
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    exact (Option.some.inj ((P1159.piece_at hr).symm.trans hp')).symm
  have hq : p.request = .terminal a t := by rw [e]; exact P562.readMosaicPiece_request ..
  obtain ⟨z, hz, hz'⟩ := Option.map_eq_some_iff.1 hD
  have hs : ∃ l, mosaicState S.real.sample a l = some z := by rw [e] at hz; exact ⟨_, hz⟩
  obtain ⟨l, hs⟩ := hs
  obtain ⟨h1, h2⟩ := P1291.state_good hb hs
  have h3 := state_blue hs
  refine ⟨D, ?_⟩
  split_ifs at hz'
  · subst hz'; exact ⟨⟨⟨p, a, t, hp, hq, hD, h⟩, h1, h2⟩, h3⟩
  · subst hz'
    have h4 := P1291.rerootAt_located h1 h2 (z.disk.boundary.idxOf z.frame.active)
    exact ⟨⟨⟨p, a, t, hp, hq, hD, h⟩, h4.1, h4.2⟩, (P1619.reroot_blue _ _).trans h3⟩

/-! The filling. -/

def termRow : SlotRowQuery → Option ℕ := fun q => match q with | .terminal i => some i | _ => none

theorem terminals_eq {S : Scene} (hF : S.Fit) : (compiledLayout S.code S.block).terminals = S.code.rows[S.block].filterMap termRow := by
  have h : (S.code.rows[S.block].filterMap termRow).Nodup := by
    refine List.Nodup.filterMap ?_ (by rw [rows_shape hF]; exact List.nodup_dedup _)
    intro q q' i h h'
    cases q <;> cases q' <;> simp_all [termRow]
  exact h.dedup

/-- The terminals of the block, numbered inside the block, are seen in the data. -/
theorem terminals_local {S : Scene} (hF : S.Fit) :
    (compiledLayout S.code S.block).terminals.map (group S).idxOf = (S.code.rows[S.block].map (localRow ⟨S.code,S.block⟩)).filterMap termRow := by
  rw [terminals_eq hF, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun q _ => ?_
  cases q <;> rfl

def shownAt (S : Scene) (r : ℕ) : S13.TaggedDisk :=
  (((finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[r]?).bind (·.terminalDisk)).getD ⟨0, S03.pointDisk⟩

theorem terminals_shown {S S' : Scene} (h : S.data = S'.data) :
    (compiledLayout S.code S.block).terminals.map (shownAt S) = (compiledLayout S'.code S'.block).terminals.map (shownAt S') := by
  have key (T : Scene) : T.data.2.2.2.2 = (compiledLayout T.code T.block).terminals.map (shownAt T) := by
    change List.ofFn (fun i : Fin (compiledLayout T.code T.block).terminals.length => shownAt T (compiledLayout T.code T.block).terminals[i]) = _
    apply List.ext_getElem <;> simp
  rw [← key, ← key, h]

theorem same_filling {S S' : Scene} (hF : S.Fit) (hF' : S'.Fit) (hP : Plain S) (h : S.data = S'.data) {k : ℕ} {D D'} (H : Term S k D) (H' : Term S' k D') :
    D'.filling = D.filling := by
  have shown {T : Scene} {E} (HT : Term T k E) {i : ℕ} (hi : member T k = some i) : shownAt T i = E.filling := by
    obtain ⟨p, a, t, h1, -, h3, -⟩ := HT.piece
    obtain ⟨i', hi', hp'⟩ := Option.bind_eq_some_iff.1 (show ((T.code.groups.getD T.block.val [])[k]?).bind _ = some p from h1)
    obtain rfl : i = i' := Option.some.inj (hi.symm.trans hi')
    simp only [shownAt, hp', Option.bind_some, MosaicPiece.terminalDisk, h3, Option.map_some, Option.getD_some]
  obtain ⟨p, a, t, -, -, -, hq⟩ := H.piece
  obtain ⟨i, hi, hr⟩ := Option.bind_eq_some_iff.1 hq
  -- the terminal stands in the list of the layout
  have hm : i ∈ (compiledLayout S.code S.block).terminals := by
    rw [terminals_eq hF]
    refine List.mem_filterMap.2 ⟨.terminal i, ?_, rfl⟩
    rw [rows_shape hF, List.mem_dedup]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_of_getElem? hi, ?_⟩)
    simp [pieceRows, hr, retainedTerminal]
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hm
  have hk : (group S).idxOf i = k := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
    rw [← h2]; exact hP.idxOf_getElem _ _
  have e1 : (compiledLayout S.code S.block).terminals.map (group S).idxOf = (compiledLayout S'.code S'.block).terminals.map (group S').idxOf := by
    rw [terminals_local hF, terminals_local hF', rows_of (same_type h)]
  have e2 := congrArg (fun l => l[j]?) e1
  have e3 := congrArg (fun l => l[j]?) (terminals_shown h)
  simp only [List.getElem?_map, hj, Option.map_some, hk] at e2 e3
  obtain ⟨i', hi', h5⟩ := Option.map_eq_some_iff.1 e2.symm
  rw [hi', Option.map_some, Option.some.injEq] at e3
  have hg : i' ∈ group S' := by
    have h6 : SlotRowQuery.terminal i' ∈ S'.code.rows[S'.block] := P1118.layout_terminal (List.mem_of_getElem? hi')
    obtain ⟨⟨g, h7, h8⟩, -⟩ := P1118.terminal_group hF'.2 h6
    simpa [group, List.getD_eq_getElem?_getD, h7] using h8
  have h6 : member S' k = some i' := by rw [← h5]; exact List.getElem?_idxOf hg
  rw [← shown H hi, ← shown H' h6, e3]

/-- The colour of a terminal is in the local type. -/
theorem same_blue {S S' : Scene} (h : S.data = S'.data) {k : ℕ} {a t} (hk : request S k = some (.terminal a t)) :
    ∃ a' t', request S' k = some (.terminal a' t') ∧ addressBlue a' = addressBlue a := by
  have key (T : Scene) : (request T k).map (fun r => (requestKind r,addressBlue r.address)) = ((blockKinds ⟨T.code,T.block⟩)[k]?).bind id := by
    unfold request member blockKinds
    rw [List.getElem?_map]
    cases (T.code.groups.getD T.block.val [])[k]? with
    | none => rfl
    | some i => rfl
  have h1 := (key S').trans ((congrArg (fun l => (l[k]?).bind id) (kinds_of (same_type h))).symm.trans (key S).symm)
  rw [hk] at h1
  obtain ⟨r, hr, h2⟩ := Option.map_eq_some_iff.1 h1
  cases r <;> simp [requestKind] at h2
  exact ⟨_, _, hr, h2⟩

end CriticalFK.P2127
#print axioms CriticalFK.P2127.term_disk
#print axioms CriticalFK.P2127.same_filling
#print axioms CriticalFK.P2127.same_blue
