import CriticalFK.P2138Lists
import CriticalFK.P2138
import CriticalFK.P2023Rank
import CriticalFK.P1736
import CriticalFK.P1345Rings

/-! P2128: what two scenes with the same data have in common at the piece number k: words of the sweeps (`data_sweep`), runs of the slices (`data_chunk`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 P1856 P2051 P2138

section one
variable {S : Scene}

/-- The piece number k from its request. -/
theorem piece_read {k : ℕ} {r} (h : request S k = some r) : ∃ i, member S k = some i ∧ (mosaicRequests S.code.key.requests)[i]? = some r ∧
    S.piece k = some (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i r) := by
  obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨i, h1, h2, by rw [piece_of h1]; exact P1159.piece_at h2⟩

theorem piece_none {k : ℕ} (h : request S k = none) : S.piece k = none := by
  cases h1 : member S k with
  | none =>
    unfold Scene.piece blockPiece
    unfold member at h1
    rw [h1]; rfl
  | some i =>
    rw [piece_of h1]
    unfold request at h
    rw [h1, Option.bind_some] at h
    simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, h]

theorem piece_valid (hF : S.Fit) {k : ℕ} {p} (h : S.piece k = some p) : p.Valid S.real.scale (mosaicRequests S.code.key.requests) S.real.marks := by
  cases h1 : member S k with
  | none =>
    unfold Scene.piece blockPiece at h
    unfold member at h1
    rw [h1] at h; cases h
  | some i =>
    rw [piece_of h1] at h
    exact hF.2.1.2.1 p (List.mem_of_getElem? h)

theorem member_one (hF : S.Fit) {k l i : ℕ} (h : member S k = some i) (h' : member S l = some i) : k = l :=
  ((K19.plain_of hF).getElem?_inj (List.getElem?_eq_some_iff.1 h).1).1 (h.trans h'.symm)

/-- Kind and colour. -/
def kc (S : Scene) (k : ℕ) : Option (ℕ × Bool) := (request S k).map fun r => (requestKind r,addressBlue r.address)
theorem kc_eq : kc S k = ((blockKinds ⟨S.code,S.block⟩)[k]?).bind id := by
  unfold kc request member blockKinds
  rw [List.getElem?_map]
  cases (S.code.groups.getD S.block.val [])[k]? with
  | none => rfl
  | some i => rfl
end one

section two
variable {S S' : Scene}

theorem kc_same (h : S.data = S'.data) (k : ℕ) : kc S k = kc S' k := by rw [kc_eq, kc_eq, kinds_of (same_type h)]

theorem ofFn_rel {α : Type} {n m : ℕ} {f : Fin n → α} {g : Fin m → α} (h : List.ofFn f = List.ofFn g) : n = m ∧ ∀ (i : ℕ) (h1 : i < n) (h2 : i < m), f ⟨i,h1⟩ = g ⟨i,h2⟩ := by
  refine ⟨by simpa using congrArg List.length h, fun i h1 h2 => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simpa [h1, h2] using this

/-- The entry of the raw block for the sweep number j. -/
theorem read_word {T : Scene} {j b v w} (hj : (mosaicRequests T.code.key.requests)[j]? = some (.sweep b v w)) {q : Fin (compiledLayout T.code T.block).sweeps.length}
    (hq : (compiledLayout T.code T.block).sweeps[q] = sweepRank (mosaicRequests T.code.key.requests) j) :
    List.ofFn ((actualBlockAtom T.code T.block T.real.sample T.real.scale T.real.marks).1.1.1.2 q) =
      (readMosaicPiece T.real.sample T.real.scale (mosaicRequests T.code.key.requests) T.real.marks j (.sweep b v w)).events.map eventDecoration := by
  refine (List.ofFn_getElem (xs := actualSweep T.real.sample T.real.scale T.code.key.requests T.real.marks (compiledLayout T.code T.block).sweeps[q])).trans ?_
  unfold actualSweep
  have := P1736.piece_rank (x := T.real.sample) (P := T.real.scale) (m := T.real.marks) MosaicRequest.isSweep hj rfl
  have e : pieceWithSweep (finiteMosaicPieces T.real.sample T.real.scale T.code.key.requests T.real.marks) (sweepRank (mosaicRequests T.code.key.requests) j) = _ := this
  rw [hq, e]; rfl

/-- **The words of a sweep.** -/
theorem data_sweep (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) {k : ℕ} {a t u a' t' u'} (hr : request S k = some (.sweep a t u)) (hr' : request S' k = some (.sweep a' t' u'))
    {p p'} (hp : S.piece k = some p) (hp' : S'.piece k = some p') : p.events.map eventDecoration = p'.events.map eventDecoration := by
  obtain ⟨i, h1, h2, h3⟩ := piece_read hr
  obtain ⟨i', h1', h2', h3'⟩ := piece_read hr'
  obtain rfl := Option.some.inj (h3.symm.trans hp)
  obtain rfl := Option.some.inj (h3'.symm.trans hp')
  have hm : sweepRank (mosaicRequests S.code.key.requests) i ∈ (compiledLayout S.code S.block).sweeps := by
    rw [sweeps_eq hF]
    exact List.mem_filterMap.2 ⟨i, List.mem_of_getElem? h1, by unfold sweepOf; rw [h2]; rfl⟩
  obtain ⟨r, hr0⟩ := List.mem_iff_getElem?.1 hm
  have hL := ofFn_rel (congrArg (fun d : Data => d.2.1) h)
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 hr0
  have hr0' := List.getElem?_eq_getElem (hL.1 ▸ hlt : r < (compiledLayout S'.code S'.block).sweeps.length)
  obtain ⟨l, i₁, _, _, _, g1, g2, g3, g4⟩ := sweep_place hF hr0
  obtain ⟨l', i₁', _, _, _, g1', g2', g3', g4'⟩ := sweep_place hF' hr0'
  obtain rfl : i₁ = i := by
    refine sweepOf_inj (h := S.code.key.requests) (v := sweepRank (mosaicRequests S.code.key.requests) i) ?_ ?_
    · unfold sweepOf; rw [g3]; exact congrArg some g4.symm
    · unfold sweepOf; rw [h2]; rfl
  obtain rfl := member_one hF h1 g2
  rw [← kinds_of (same_type h), g1] at g1'
  obtain rfl := Option.some.inj g1'
  obtain rfl := Option.some.inj (h1'.symm.trans g2')
  have key := hL.2 r hlt (hL.1 ▸ hlt)
  rw [read_word h2 hget, read_word h2' g4'] at key
  exact key

/-- The number of letters of the class j of a panel. -/
def size {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (j : ℕ) : ℕ := ((List.finRange r.length).filter fun i => r.baseIndex i = j).length

theorem outer_bound (T : Scene) (hF : T.Fit) {i : ℕ} (h : SlotRowQuery.outer i ∈ T.code.rows[T.block]) : i < T.code.key.schema.chunks := by
  have h1 : i ∈ (T.code.rows[T.block]).filterMap P2023.outerOf? := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [P2023.rows_outer hF.1.1 hF.2 T.block] at h1
  obtain ⟨j, h2, rfl⟩ := List.mem_map.1 h1
  obtain ⟨r, h3, h4⟩ := P2153.isC_some (List.mem_filter.1 h2).2
  exact (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ h3 h4)).1

def runsOf {x : PalmSample} (p : MosaicPiece x) : List ℕ := (List.range p.outerCount).map fun k => size p.panel (p.outerStart + k) - 1

/-- The entry of the raw block for the slice number j. -/
theorem read_runs {T : Scene} {j n : ℕ} {v} (hj : (mosaicRequests T.code.key.requests)[j]? = some v) (hv : v.isChunk = true) {c : Fin T.code.key.schema.chunks} (hc : (compiledLayout T.code T.block).chunks[n]? = some c)
    (hq : c.val = chunkRank (mosaicRequests T.code.key.requests) j) {p} (hp : p = readMosaicPiece T.real.sample T.real.scale (mosaicRequests T.code.key.requests) T.real.marks j v) :
    (T.data.2.2.1)[n]? = some (p.outerCount,runsOf p) := by
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 hc
  have h1 := P1736.piece_rank (x := T.real.sample) (P := T.real.scale) (m := T.real.marks) MosaicRequest.isChunk hj hv
  have h2 : pieceWithChunk (finiteMosaicPieces T.real.sample T.real.scale T.code.key.requests T.real.marks) c.val = some p := by rw [hq, hp]; exact h1
  have h3 : (T.data.2.2.1)[n]? = some (((pieceWithChunk (finiteMosaicPieces T.real.sample T.real.scale T.code.key.requests T.real.marks) ((compiledLayout T.code T.block).chunks[n]).val).map (·.outerCount)).getD 0,
      actualChunkRuns T.real.sample T.real.scale T.code.key.requests T.real.marks ((compiledLayout T.code T.block).chunks[n]).val) := by
    change (List.ofFn _)[n]? = _
    rw [List.getElem?_ofFn, dite_eq_left b1]; rfl
  rw [h3, b2]
  unfold actualChunkRuns
  rw [h2]; rfl

end two
end CriticalFK.P2128
#print axioms CriticalFK.P2128.data_sweep
#print axioms CriticalFK.P2128.read_runs
