import CriticalFK.P2047Same

/-! P2047, two good scenes with the same data have the same cells (`twins`): the raw word of a sweep and the runs of a ring are found in the data at a number which only the
kinds of the pieces and the rows of the block tell (`word_at`, `runs_at`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2047
open I01 I01.Wiring S03 P1856 P2138 P2051
open P2129 (Ringed Num pc rq adm num_of_piece)
open P865 (request_eq)

/-! ### Numbers of rings -/

def outRow : SlotRowQuery → Option ℕ := fun q => match q with | .outer i => some i | _ => none
/-- Rank of the piece number i, if it is a ring. -/
def ringNo (h i : ℕ) : Option ℕ := ((mosaicRequests h)[i]?).bind fun q => if q.isChunk then some (chunkRank (mosaicRequests h) i) else none

theorem ringNo_inj {h i j v : ℕ} (hi : ringNo h i = some v) (hj : ringNo h j = some v) : i = j := by
  have lt {q : MosaicRequests} {i j : ℕ} {r} (hi : q[i]? = some r) (hr : r.isChunk = true) (hij : i < j) : chunkRank q i < chunkRank q j := by
    unfold chunkRank
    have h1 : ((q.take (i+1)).filter MosaicRequest.isChunk).length = ((q.take i).filter MosaicRequest.isChunk).length + 1 := by
      rw [List.take_add_one, hi]; simp [hr]
    have h2 : (q.take (i+1)).Sublist (q.take j) := (List.take_prefix_take_left (l := q) (by omega : i+1 ≤ j)).sublist
    have := (h2.filter MosaicRequest.isChunk).length_le
    omega
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.1 hi
  obtain ⟨r', h3, h4⟩ := Option.bind_eq_some_iff.1 hj
  split_ifs at h2 h4 with h5 h6
  have e := (Option.some.inj h2).trans (Option.some.inj h4).symm
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd e (lt h1 h5 h).ne
  · exact h
  · exact absurd e (lt h3 h6 h).ne'

theorem filterMap_at {α β : Type} (ψ : α → Option β) (L : List α) {k : ℕ} {a : α} {v : β} (h : L[k]? = some a) (hv : ψ a = some v) :
    (L.filterMap ψ)[((L.take k).filterMap ψ).length]? = some v := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  have h3 : L.filterMap ψ = (L.take k).filterMap ψ ++ v :: (L.drop (k+1)).filterMap ψ := by
    conv_lhs => rw [← List.take_append_drop k L]
    rw [List.filterMap_append, List.drop_eq_getElem_cons h1, h2, List.filterMap_cons_some hv]
  rw [h3, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

/-- The kind is a ring. -/
def ringKind (o : Option (ℕ × Bool)) : Bool := (o.map fun a => decide (a.1 = 3 ∨ a.1 = 4 ∨ a.1 = 5)).getD false

theorem no_length (h : ℕ) (L : List ℕ) : (L.filterMap (ringNo h)).length = (L.map fun i => ((mosaicRequests h)[i]?).map fun r => (requestKind r,addressBlue r.address)).countP ringKind := by
  rw [List.length_filterMap_eq_countP, List.countP_map]
  refine List.countP_congr fun i _ => ?_
  unfold ringNo ringKind
  simp only [Function.comp]
  cases (mosaicRequests h)[i]? with
  | none => simp
  | some r => cases r <;> simp [MosaicRequest.isChunk, requestKind]

theorem chunk_of {r : MosaicRequest} (hr : IsRow r) : r.isChunk = true := by
  rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩ <;> rfl

section scene
variable {S : Scene}

theorem outs_eq (hF : S.Fit) : S.code.rows[S.block].filterMap outRow = (group S).filterMap (ringNo S.code.key.requests) := by
  have hφ : ∀ a a' b, outRow a = some b → outRow a' = some b → a = a' := by
    intro a a' b h h'
    cases a <;> cases a' <;> simp_all [outRow]
  rw [← rows_kind (φ := outRow) hF hφ (fun i => ?_) (fun _ _ _ _ => ⟨rfl, rfl⟩) fun i j v => ringNo_inj]
  · have h1 : (S.code.rows[S.block]).Nodup := by rw [rows_shape hF]; exact List.nodup_dedup _
    have h2 : (S.code.rows[S.block].filterMap outRow).Nodup := h1.filterMap fun a a' b h h' => hφ a a' b h h'
    have h3 : ∀ I : DecidableEq ℕ, @List.dedup ℕ I (S.code.rows[S.block].filterMap outRow) = S.code.rows[S.block].filterMap outRow := fun I => @List.Nodup.dedup ℕ I _ h2
    rw [h3]
  · unfold pieceRows ringNo
    cases h : (mosaicRequests S.code.key.requests)[i]? with
    | none => rfl
    | some q => cases q <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep, retainedTerminal, h, outRow]

/-- Number of the ring k among the rings of the data. -/
def ringAt (S : Scene) (k : ℕ) : Option ℕ :=
  (((S.code.rows[S.block]).map (localRow ⟨S.code,S.block⟩)).filterMap outRow)[((blockKinds ⟨S.code,S.block⟩).take k).countP ringKind]?

theorem runs_at (hF : S.Fit) {k i r} (H : Num S k i r) (hr : IsRow r) : ∃ d N, ringAt S k = some d ∧ S.data.2.2.1[d]? = some (N,runsOf (pc S i r)) := by
  have hc := chunk_of hr
  have hq : (mosaicRequests S.code.key.requests)[i]? = some r := H.2
  have h1 : ringNo S.code.key.requests i = some (chunkRank (mosaicRequests S.code.key.requests) i) := by simp [ringNo, hq, hc]
  have h2 := filterMap_at (ringNo S.code.key.requests) (group S) H.1 h1
  rw [no_length, ← outs_eq hF] at h2
  set v := chunkRank (mosaicRequests S.code.key.requests) i with hv
  set L := (compiledLayout S.code S.block).chunks with hL
  have h3 : ((S.code.rows[S.block]).map (localRow ⟨S.code,S.block⟩)).filterMap outRow = (S.code.rows[S.block].filterMap outRow).map fun j => (L.map (·.val)).idxOf j := by
    rw [List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun q _ => ?_
    cases q <;> rfl
  have hlt : v < S.code.key.schema.chunks := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hq hc)).1
  have h4 : (⟨v,hlt⟩ : Fin S.code.key.schema.chunks) ∈ L := by
    rw [hL]
    unfold compiledLayout FiniteChartCode.localChunks
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]
    obtain ⟨q, h5, h6⟩ := List.mem_filterMap.1 (List.mem_of_getElem? h2)
    cases q <;> simp only [outRow, Option.some.injEq, reduceCtorEq] at h6
    exact h6 ▸ h5
  have h5 : v ∈ L.map (·.val) := List.mem_map.2 ⟨_, h4, rfl⟩
  have h6 : (L.map (·.val))[(L.map (·.val)).idxOf v]? = some v := List.getElem?_idxOf h5
  set d := (L.map (·.val)).idxOf v with hd
  obtain ⟨f, h7, h8⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans h6)
  obtain ⟨h9, h10⟩ := List.getElem?_eq_some_iff.1 h7
  refine ⟨d, ((pieceWithChunk (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) L[d].val).map (·.outerCount)).getD 0, ?_, ?_⟩
  · unfold ringAt
    rw [h3, List.getElem?_map]
    have : ((blockKinds ⟨S.code,S.block⟩).take k) = ((group S).take k).map fun i => ((mosaicRequests S.code.key.requests)[i]?).map fun r => (requestKind r,addressBlue r.address) := by
      unfold blockKinds; rw [List.map_take]
    rw [this, h2]; rfl
  · have g1 : S.data.2.2.1[d]? = some (((pieceWithChunk (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) L[d].val).map (·.outerCount)).getD 0,
        actualChunkRuns S.real.sample S.real.scale S.code.key.requests S.real.marks L[d].val) := by
      change (List.ofFn _)[d]? = _
      rw [List.getElem?_ofFn, dite_eq_left h9]; rfl
    rw [g1]
    have g2 : L[d].val = v := (congrArg Fin.val h10).trans h8
    have g3 := P865.outer_value (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) hq hc
    refine congrArg some (Prod.ext rfl ?_)
    dsimp only
    rw [g2]
    unfold actualChunkRuns
    rw [hv, g3]; rfl

/-- **The raw word of the sweep k.** -/
theorem word_at (hF : S.Fit) {k r₀ : ℕ} (h : placeIn (kindsOf S.data.1) 1 r₀ = some k) (hr : r₀ < S.data.2.1.length) {i r} (H : Num S k i r) :
    S.data.2.1[r₀]? = some ((pc S i r).events.map eventDecoration) := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  have hl : S.data.2.1.length = (compiledLayout S.code S.block).sweeps.length := List.length_ofFn
  have hr' : r₀ < (compiledLayout S.code S.block).sweeps.length := hl ▸ hr
  obtain ⟨k', i', a, t, u, g1, g2, g3, g5⟩ := sweep_place hF (List.getElem?_eq_getElem hr')
  rw [hK] at h
  obtain rfl : k' = k := Option.some.inj (g1.symm.trans h)
  obtain rfl : i' = i := Option.some.inj (g2.symm.trans H.1)
  obtain rfl : _ = r := Option.some.inj (g3.symm.trans H.2)
  have g6 := P865.sweep_value (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3 rfl
  rw [← g5] at g6
  change (List.ofFn fun i => List.ofFn ((actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks).1.1.1.2 i))[r₀]? = _
  rw [List.getElem?_ofFn, dite_eq_left hr']
  have w2 : List.ofFn ((actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks).1.1.1.2 ⟨r₀,hr'⟩) =
      actualSweep S.real.sample S.real.scale S.code.key.requests S.real.marks (compiledLayout S.code S.block).sweeps[r₀] := List.ofFn_getElem
  rw [w2]
  simp only [actualSweep, g6, Option.map_some, Option.getD_some]

theorem sweep_no (hF : S.Fit) {k i a t u} (H : Num S k i (.sweep a t u)) : ∃ r₀, placeIn (kindsOf S.data.1) 1 r₀ = some k ∧ r₀ < S.data.2.1.length := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  have hq : (mosaicRequests S.code.key.requests)[i]? = some (.sweep a t u) := H.2
  have h1 : sweepOf S.code.key.requests i = some (sweepRank (mosaicRequests S.code.key.requests) i) := by simp [sweepOf, hq, MosaicRequest.isSweep]
  have h2 := filterMap_at (sweepOf S.code.key.requests) (group S) H.1 h1
  rw [← sweeps_eq hF] at h2
  obtain ⟨k', i', a', t', u', g1, g2, g3, g5⟩ := sweep_place hF h2
  have h3 : sweepOf S.code.key.requests i' = some (sweepRank (mosaicRequests S.code.key.requests) i') := by simp [sweepOf, g3, MosaicRequest.isSweep]
  obtain rfl : i' = i := sweepOf_inj h3 (g5 ▸ h1)
  obtain rfl := K19.member_unique hF g2 H.1
  refine ⟨_, hK ▸ g1, ?_⟩
  exact (List.getElem?_eq_some_iff.1 h2).1.trans_eq (List.length_ofFn (f := fun i => List.ofFn ((actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks).1.1.1.2 i))).symm

theorem num_of_kind {k d} (h : (kindsOf S.data.1)[k]? = some (some d)) : ∃ i r, Num S k i r := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  rw [hK] at h
  unfold blockKinds at h
  rw [List.getElem?_map] at h
  obtain ⟨i, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨r, h3, -⟩ := Option.map_eq_some_iff.1 h2
  exact ⟨i, r, h1, h3⟩
end scene

theorem sits_word {S : Scene} {k i a t u n l} (_ : Num S k i (.sweep a t u)) : Sits (pc S i (.sweep a t u)) n l ↔ ∃ w l', ((pc S i (.sweep a t u)).events.map eventDecoration)[l]? = some w ∧
    l' < fullLen w ∧ n = ((((pc S i (.sweep a t u)).events.map eventDecoration).take l).map fullLen).sum + l' := by
  constructor
  · rintro ⟨e, l', h1, h2, h3⟩
    exact ⟨_, l', by rw [List.getElem?_map, h1]; rfl, h2, h3⟩
  · rintro ⟨w, l', h1, h2, h3⟩
    rw [List.getElem?_map] at h1
    obtain ⟨e, h4, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨e, l', h4, h2, h3⟩

/-- **Same data, same cells.** -/
theorem twins : Twins := by
  rintro S S' ⟨hF, x₀, P₀, m₀, M⟩ ⟨hF', -⟩ hd k
  by_cases h0 : ∃ i r, Num S k i r
  swap
  · have h1 : ¬ ∃ i r, Num S' k i r := fun ⟨i, r, H⟩ => h0 (num_of_kind (hd ▸ kinds_at H))
    have none {T : Scene} (h : ¬ ∃ i r, Num T k i r) : T.piece k = none := by
      cases hp : T.piece k with
      | none => rfl
      | some p => obtain ⟨i, r, H, -⟩ := num_of_piece hp; exact absurd ⟨i, r, H⟩ h
    refine ⟨by simp [count, none h0, none h1], ?_⟩
    rintro n l ⟨p, hp, -⟩
    rw [none h0] at hp; cases hp
  obtain ⟨i, r, H⟩ := h0
  obtain ⟨i', r', H'⟩ := num_of_kind (S := S') (hd ▸ kinds_at H)
  have hκ : requestKind r' = requestKind r := kind_of_num H' (hd ▸ kind_num H)
  rw [count_num H, count_num H']
  suffices h : size (pc S i r) = size (pc S' i' r') ∧ ∀ n l, Sits (pc S i r) n l → Sits (pc S' i' r') n l from
    ⟨h.1, fun n l hn => (at_num H').2 (h.2 n l ((at_num H).1 hn))⟩
  rcases row_or r with ⟨a, t, u, rfl⟩ | hr | ho
  · obtain ⟨a', t', u', rfl⟩ : ∃ a' t' u', r' = .sweep a' t' u' := by cases r' <;> simp [requestKind] at hκ ⊢
    obtain ⟨r₀, h1, h2⟩ := sweep_no hF H
    have h3 := word_at hF h1 h2 H
    rw [hd] at h1 h2 h3
    have h4 := Option.some.inj (h3.symm.trans (word_at hF' h1 h2 H'))
    refine ⟨?_, fun n l hn => ?_⟩
    · have := congrArg List.length h4
      rw [List.length_map, List.length_map] at this
      exact this
    · rw [sits_word H'] ; rw [sits_word H] at hn
      rwa [← h4]
  · have hr' : IsRow r' := by
      rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩ <;> unfold IsRow <;> cases r' <;> simp [requestKind] at hκ ⊢
    obtain ⟨d, N, h1, h2⟩ := runs_at hF H hr
    obtain ⟨d', N', h3, h4⟩ := runs_at hF' H' hr'
    have h5 : ringAt S k = ringAt S' k := by
      unfold ringAt
      rw [rows_of (same_type hd), kinds_of (same_type hd)]
    obtain rfl : d = d' := Option.some.inj (h1.symm.trans (h5.trans h3))
    rw [hd] at h2
    have h6 := congrArg Prod.snd (Option.some.inj (h2.symm.trans h4))
    obtain ⟨g1, g2⟩ := (piece_proper hF H hr).same (piece_proper hF' H' hr') (M.sided hF hF' hd.symm k _ _ H.piece H'.piece) h6
    refine ⟨g2, fun n l hn => ?_⟩
    rw [row_sits (by rw [request_eq]; exact hr')]; rw [row_sits (by rw [request_eq]; exact hr), g1] at hn
    exact hn
  · have hn : ¬ Long (requestKind r) := by
      intro h
      rcases of_long h with ⟨a, t, u, rfl⟩ | h
      · simp at ho
      · unfold IsRow at h; rcases ho with ⟨a, t, rfl⟩ | ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ <;> simp at h
    have none {T : Scene} {i r} (h : ¬ Long (requestKind r)) : size (pc T i r) = 0 ∧ ∀ n l, ¬ Sits (pc T i r) n l := by
      have hq : (pc T i r).request = r := request_eq ..
      unfold size Sits
      rw [hq]
      cases r <;> simp [Long, requestKind] at h ⊢
    exact ⟨(none hn).1.trans (none (hκ ▸ hn)).1.symm, fun n l h => absurd h ((none hn).2 n l)⟩
end CriticalFK.P2047
#print axioms CriticalFK.P2047.twins
