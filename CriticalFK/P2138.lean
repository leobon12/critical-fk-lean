import CriticalFK.P2138Steps
import CriticalFK.P865Affine
import CriticalFK.P2046Plan
import CriticalFK.P1340Entry

/-! P2138: **`P2046.Gap1`**, the places in the raw block. `fillAt` and `posAt` are read from the data; a triangle of a disk stands in no other piece
(`PiecesDisjoint`, `K19.member_unique`) and at no other place of its own piece (`child_only`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2138
open I01 S03 P1856 P872 P2051

/-- The raw filling of the disk number e. -/
def fillAt (d : Data) (e : ℕ) : Option S08.Filling := ((rawDisks d.2)[e]?).map Prod.fst

/-- The places of the sides of the disk number e. -/
def posAt (d : Data) (e : ℕ) : P2046.Slots := match (rawDisks d.2)[e]? with
  | none => []
  | some (D,(false,r,_)) => match placeIn (kindsOf d.1) 6 r with
    | none => []
    | some k => (List.range (diskDarts D.2).length).map fun n => ((k,n),n)
  | some (D,(true,r,s)) => match placeIn (kindsOf d.1) 1 r with
    | none => []
    | some k => (List.range (diskDarts D.2).length).map fun n => ((k,offset (d.2.1.getD r []) s + n),n)

/-- Every triangle at a side of a piece lies in the cell of the piece. -/
theorem side_cell {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j n : ℕ} (hj : (finiteMosaicPieces x P h m)[j]? = some p) {v}
    (hn : (P1856.rawSides p)[n]? = some (.inl v)) : range (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val v) ⊆ p.cell := by
  have hg := P1118.piece_get hj
  have hm := List.mem_of_getElem? hn
  cases hr : p.request with
  | fresh a => simp [P1856.rawSides, MosaicPiece.sides, hr] at hm
  | central t u =>
    have hm := (P1856.raw_central hr).mem_iff.1 hm
    unfold MosaicPiece.cell; rw [hr]; exact slice_side hm
  | chunk a ε t u =>
    simp only [P1856.rawSides, MosaicPiece.sides, hr] at hm
    unfold MosaicPiece.cell; rw [hr]; exact slice_side hm
  | face a ε =>
    simp only [P1856.rawSides, MosaicPiece.sides, hr] at hm
    unfold MosaicPiece.cell; rw [hr]; exact slice_side hm
  | sweep a t u =>
    rw [hr] at hg
    exact sweep_cell hr hg (by simpa only [P1856.rawSides, hr] using hn)
  | bridge a ε =>
    exfalso
    simp only [P1856.rawSides, MosaicPiece.sides, hr] at hm
    rw [hr] at hg
    cases hJ : mosaicJump x a P ε false (m.2[j]?.getD 0) with
    | none =>
      have h1 : p.before = none := by rw [hg]; simp only [readMosaicPiece, MosaicRequest.address, hJ]
      simp [h1] at hm
    | some y =>
      obtain ⟨l, e⟩ := y
      have h1 : p.before = mosaicState x a l := by rw [hg]; simp only [readMosaicPiece, MosaicRequest.address, hJ]
      obtain ⟨-, he, -⟩ := P874.requestJump_spec hJ
      obtain ⟨c, hc⟩ := P1118.caller_of_trace he
      obtain ⟨z, hz, hv, hx, -⟩ := step_data hc he
      rw [h1, hz] at hm
      exact active_base (P874.active_boundary hv.1) hx hm
  | terminal a t =>
    simp only [P1856.rawSides, hr] at hm
    cases hD : p.terminalCell with
    | none => simp [hD] at hm
    | some D =>
      simp only [hD, Option.map_some, Option.getD_some] at hm
      obtain ⟨-, h1⟩ := P1118.terminal_darts hj hr hD
      obtain ⟨z, hz, -⟩ := Option.map_eq_some_iff.1 hD
      have h2 : p.ownedDarts = range z.disk.dart := by unfold MosaicPiece.ownedDarts; rw [hr, hz]; rfl
      have h3 : Exact z.disk := by
        rw [hg, hr] at hz
        exact (P1118.state_fit (x := x) (a := a) (i := requestStep x P (mosaicRequests h) m a t) hz).exact
      unfold MosaicPiece.cell
      rw [hr, hz]
      exact disk_side h3 (h2 ▸ h1 ▸ mem_sides.1 hm)

section scene
variable {S : Scene}

theorem piece_of {k i : ℕ} (h : member S k = some i) : S.piece k = (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? := by
  unfold member at h
  unfold Scene.piece blockPiece
  rw [h]; rfl

/-- A triangle which stands in two pieces of the block stands in one. -/
theorem one_piece (hF : S.Fit) {k k' n n' : ℕ} {p p'} {v} (hp : S.piece k = some p) (hp' : S.piece k' = some p')
    (hn : (P1856.rawSides p)[n]? = some (.inl v)) (hn' : (P1856.rawSides p')[n']? = some (.inl v)) : k = k' := by
  obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k]?).bind _ = some p from hp)
  obtain ⟨j, hj, hj'⟩ := Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k']?).bind _ = some p' from hp')
  have hD : PiecesDisjoint S.real.sample S.real.scale S.code.key.requests S.real.marks := hF.2.1.2.2.2.2.2.2.2.2.1
  have h1 := side_cell hi' hn
  have h2 := side_cell hj' hn'
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 hi'
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hj'
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · have := List.pairwise_iff_getElem.1 hD.2.2 i j h3 h5 h
    rw [h4, h6] at this
    exact absurd ⟨h1, h2⟩ (this v)
  · exact K19.member_unique hF hi hj
  · have := List.pairwise_iff_getElem.1 hD.2.2 j i h5 h3 h
    rw [h4, h6] at this
    exact absurd ⟨h2, h1⟩ (this v)

theorem flag_side {i n : ℕ} {v} (h : S.flag (i,n,false) = some v) : ∃ p, S.piece i = some p ∧ (P1856.rawSides p)[n]? = some (.inl v) := by
  unfold Scene.flag at h
  obtain ⟨w, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : w = v := by simpa using h2
  obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨p, h5, h6⟩ := Option.bind_eq_some_iff.1 h3
  exact ⟨p, h5, by rw [h6, P874.crossed_some h4]⟩

/-- **The disk number e**: it is there, its filling and its places are read from the data. -/
theorem disk_read (hF : S.Fit) (e : ℕ) : (P2046.diskOf S e = none ∧ (rawDisks S.data.2)[e]? = none) ∨
    ∃ D k p, ∃ o : ℕ, P2046.diskOf S e = some D ∧ fillAt S.data e = some D.filling ∧ S.piece k = some p ∧
      posAt S.data e = (List.range (diskDarts D.filling.2).length).map (fun n => ((k,o+n),n)) ∧
      (∀ n' d, D.sides[n']? = some d → (P1856.rawSides p)[o+n']? = some d) ∧
      ∀ n v, (.inl v : TutteSide S.map) ∈ range D.dart → (P1856.rawSides p)[n]? = some (.inl v) → ∃ n', n = o + n' ∧ D.sides[n']? = some (.inl v) := by
  set A := actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks with hA
  have h0 : rawDisks S.data.2 = blockDisks A := raw_disks A
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  by_cases hi : (blockDisks A).length ≤ e
  · refine .inl ⟨?_, by rw [h0]; exact List.getElem?_eq_none hi⟩
    unfold P2046.diskOf actualBlockDisk
    exact ite_eq_left hi
  right
  have h1 : (blockDisks A)[e]? = some (blockDiskAt A e) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hdisk := P1340.actualDisk_iff (c := S.code) (b := S.block) (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) hi
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hr⟩ | ⟨r, s, hr⟩
  · -- a terminal
    replace h1 := h1.trans (congrArg some hr)
    have hs : (compiledLayout S.code S.block).terminals[r.val]? = some (compiledLayout S.code S.block).terminals[r] := List.getElem?_eq_getElem r.isLt
    obtain ⟨k, a, t, g1, g2, g3⟩ := terminal_place hF hs
    have g4 := P1159.piece_at (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3
    set p := readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks (compiledLayout S.code S.block).terminals[r] (.terminal a t) with hp
    have hq : p.request = .terminal a t := P562.readMosaicPiece_request ..
    have hv := (hF.2.1.2.1 p (List.mem_of_getElem? g4)).2.2.1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv
    obtain ⟨D, hD⟩ : ∃ D, p.terminalCell = some D := by unfold MosaicPiece.terminalCell; rw [hz]; exact ⟨_, rfl⟩
    have hD' : P2046.diskOf S e = some D := (hdisk D).2 (by
      rw [hr]
      simp only [Bool.false_eq_true, ite_false, hs, Option.bind_some, g4, hD])
    have hfill : A.2 r = D.filling := by
      change (((finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[(compiledLayout S.code S.block).terminals[r]]?).bind (·.terminalDisk)).getD _ = _
      rw [g4, Option.bind_some, MosaicPiece.terminalDisk, hD]; rfl
    have hraw : P1856.rawSides p = D.sides := by simp only [P1856.rawSides, hq, hD, Option.map_some, Option.getD_some]
    rw [hfill] at h1
    refine ⟨D, k, p, 0, hD', ?_, (piece_of g2).trans g4, ?_, fun n' d h => ?_, fun n v _ h => ⟨n, (Nat.zero_add n).symm, hraw ▸ h⟩⟩
    · unfold fillAt; rw [h0, h1]; rfl
    · unfold posAt
      rw [h0, h1, hK]
      simp only [g1, Nat.zero_add]
    · rw [Nat.zero_add, hraw]; exact h
  · -- a sweep
    replace h1 := h1.trans (congrArg some hr)
    have hs : (compiledLayout S.code S.block).sweeps[r.val]? = some (compiledLayout S.code S.block).sweeps[r] := List.getElem?_eq_getElem r.isLt
    obtain ⟨k, i, a, t, u, g1, g2, g3, g5⟩ := sweep_place hF hs
    have g4 := P1159.piece_at (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3
    have g6 := P865.sweep_value (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3 rfl
    rw [← g5] at g6
    set p := readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.sweep a t u) with hp
    have hq : p.request = .sweep a t u := P562.readMosaicPiece_request ..
    obtain ⟨p', ev, g7, g8, g9⟩ := P1340.sweep_length (c := S.code) (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) s.val s.isLt
    obtain rfl : p' = p := Option.some.inj (g7.symm.trans g6)
    have hD' : P2046.diskOf S e = some ev.child := (hdisk _).2 (by
      rw [hr]
      simp only [ite_true, hs, Option.bind_some, g6, g8])
    have hfill : (A.1.1.1.2 r s).2.2 = ev.child.filling := g9
    have hword : S.data.2.1.getD r [] = p.events.map eventDecoration := by
      have w1 : S.data.2.1[r.val]? = some (List.ofFn (A.1.1.1.2 r)) := by
        change (List.ofFn fun i => List.ofFn (A.1.1.1.2 i))[r.val]? = _
        rw [List.getElem?_ofFn, dite_eq_left r.isLt]
      have w2 : List.ofFn (A.1.1.1.2 r) = actualSweep S.real.sample S.real.scale S.code.key.requests S.real.marks (compiledLayout S.code S.block).sweeps[r] :=
        List.ofFn_getElem
      rw [List.getD_eq_getElem?_getD, w1, Option.getD_some, w2]
      simp only [actualSweep, g6, Option.map_some, Option.getD_some]
    have hraw : P1856.rawSides p = p.sides := by simp only [P1856.rawSides, hq]
    rw [hfill] at h1
    refine ⟨ev.child, k, p, offset (p.events.map eventDecoration) s, hD', ?_, (piece_of g2).trans g4, ?_, fun n' d h => ?_, fun n v h h' => ?_⟩
    · unfold fillAt; rw [h0, h1]; rfl
    · unfold posAt
      rw [h0, h1, hK]
      simp only [g1, hword]
    · rw [hraw]; exact child_place hq hp g8 h
    · exact child_only hq hp g8 h (hraw ▸ h')
end scene

/-- **`fillAt` and `posAt` read the raw block.** -/
theorem reads : P2046.ReadsSlots fillAt posAt := by
  intro S hF _ e
  rcases disk_read hF e with ⟨h1, h2⟩ | ⟨D, k, p, o, h1, h2, h3, h4, h5, h6⟩
  · refine ⟨by unfold fillAt; rw [h1, h2]; rfl, fun D hD => ?_⟩
    rw [h1] at hD; cases hD
  refine ⟨by rw [h2, h1]; rfl, fun D' hD' => ?_⟩
  obtain rfl : D = D' := Option.some.inj (h1.symm.trans hD')
  have get {n' : ℕ} : n' < (diskDarts D.filling.2).length ↔ n' < D.sides.length := by rw [sides_length]
  refine ⟨fun i n v hI hv => ?_, fun q hq v hv => ?_⟩
  · obtain ⟨p', g1, g2⟩ := flag_side hv
    obtain ⟨D₁, g3, p₁, g4, d, g5⟩ := hI
    obtain rfl : D = D₁ := Option.some.inj (h1.symm.trans g3)
    obtain rfl : p' = p₁ := Option.some.inj (g1.symm.trans g4)
    have g6 : (.inl v : TutteSide S.map) ∈ range D.dart := ⟨d, Option.some.inj (g5.symm.trans g2)⟩
    obtain ⟨l, g7⟩ := List.getElem?_of_mem (mem_sides.2 g6)
    obtain rfl : k = i := one_piece hF h3 g1 (h5 l _ g7) g2
    obtain rfl : p = p' := Option.some.inj (h3.symm.trans g1)
    obtain ⟨n', rfl, g8⟩ := h6 n v g6 g2
    refine ⟨n', ?_, g8⟩
    rw [h4]
    exact List.mem_map.2 ⟨n', List.mem_range.2 (get.2 (List.getElem?_eq_some_iff.1 g8).1), rfl⟩
  · rw [h4] at hq
    obtain ⟨n', h7, rfl⟩ := List.mem_map.1 hq
    obtain ⟨p', g1, g2⟩ := flag_side hv
    obtain rfl : p = p' := Option.some.inj (h3.symm.trans g1)
    have g3 : D.sides[n']? = some (D.sides[n']'(get.1 (List.mem_range.1 h7))) := List.getElem?_eq_getElem _
    rw [g3]
    exact (h5 _ _ g3).symm.trans g2

/-- **Places in the raw block** (`P2046.Gap1`). -/
theorem Gap1_of : CriticalFK.P2046.Gap1 := ⟨fillAt, posAt, reads⟩

end CriticalFK.P2138
#print axioms CriticalFK.P2138.Gap1_of
