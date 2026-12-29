import CriticalFK.P2153Chart
import CriticalFK.K19
import CriticalFK.P1998Defs

/-! P2023: chunk number n of two blocks of one local type is the piece at one and the same position k in both blocks (`same_position`). -/
set_option autoImplicit false
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2023
open I01 P2153

def outerOf? : SlotRowQuery → Option ℕ | .outer i => some i | _ => none

theorem filterMap_dedup {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → Option B) (hf : ∀ a a' b, f a = some b → f a' = some b → a = a') (l : List A) :
    l.dedup.filterMap f = (l.filterMap f).dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : a ∈ l
    · rw [List.dedup_cons_of_mem ha, ih]
      cases h : f a with
      | none => rw [List.filterMap_cons_none h]
      | some b => rw [List.filterMap_cons_some h, List.dedup_cons_of_mem (List.mem_filterMap.2 ⟨a, ha, h⟩)]
    · rw [List.dedup_cons_of_notMem ha]
      cases h : f a with
      | none => rw [List.filterMap_cons_none h, List.filterMap_cons_none h, ih]
      | some b =>
        rw [List.filterMap_cons_some h, List.filterMap_cons_some h, ih, List.dedup_cons_of_notMem fun hm => ?_]
        obtain ⟨a', h1, h2⟩ := List.mem_filterMap.1 hm
        exact ha (hf a a' b h h2 ▸ h1)

theorem outer_inj (a a' : SlotRowQuery) (b : ℕ) (h : outerOf? a = some b) (h' : outerOf? a' = some b) : a = a' := by
  cases a <;> simp only [outerOf?, reduceCtorEq, Option.some.injEq] at h
  cases a' <;> simp only [outerOf?, reduceCtorEq, Option.some.injEq] at h'
  rw [h, h']

theorem piece_outer (h i : ℕ) : (pieceRows h i).filterMap outerOf? = if isC h i then [chunkRank (mosaicRequests h) i] else [] := by
  unfold pieceRows isC
  cases (mosaicRequests h)[i]? with
  | none => rfl
  | some r => simp only [Option.map_some, Option.getD_some, List.filterMap_append]; split_ifs <;> rfl

theorem pieces_outer (h : ℕ) (J : List ℕ) : (J.flatMap (pieceRows h)).filterMap outerOf? = (J.filter (isC h)).map (chunkRank (mosaicRequests h)) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, piece_outer, List.filter_cons]
    split_ifs <;> rfl

theorem transport_outer (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (J : List ℕ) : (transportRows x P h m J).filterMap outerOf? = [] := by
  refine List.filterMap_eq_nil_iff.2 fun q hq => ?_
  unfold transportRows at hq
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨_, -, _, -, _, -, rfl | rfl⟩ := hq <;> rfl

/-- The slices among the rows, in the order of the pieces. -/
theorem rows_outer {c : FiniteChartCode} (hs : c.Separable) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) (b : Fin c.blocks) :
    (c.rows[b]).filterMap outerOf? = ((c.groups.getD b.val []).filter (isC c.key.requests)).map (chunkRank (mosaicRequests c.key.requests)) := by
  have e1 : c.rows = c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup :=
    (congrArg FiniteChartCode.rows hR.2).symm
  have hb : b.val < c.groups.length := by
    have := b.2.trans_eq ((congrArg List.length e1).trans (List.length_map _)); exact this
  have e2 : c.rows[b] = ((c.groups.getD b.val []).flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m (c.groups.getD b.val [])).dedup := by
    have : c.rows[b.val]? = some ((c.groups[b.val].flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m c.groups[b.val]).dedup) := by rw [e1, List.getElem?_map, List.getElem?_eq_getElem hb]; rfl
    rw [Fin.getElem_fin, (List.getElem?_eq_some_iff.1 this).2, List.getD_eq_getElem _ _ hb]
  rw [e2, filterMap_dedup _ outer_inj, List.filterMap_append, pieces_outer, transport_outer, List.append_nil]
  refine List.Nodup.dedup ?_
  refine List.Nodup.map_on (fun i hi j hj e => ?_) ((K19.block_nodup hs b.val).filter _)
  obtain ⟨r, a1, a2⟩ := isC_some (List.mem_filter.1 hi).2
  obtain ⟨r', b1, b2⟩ := isC_some (List.mem_filter.1 hj).2
  rcases lt_trichotomy i j with k | k | k
  · exact absurd e (rank_lt _ _ a1 a2 k).ne
  · exact k
  · exact absurd e (rank_lt _ _ b1 b2 k).ne'

theorem filter_twin {A B : Type} (f : A → Bool) (g : B → Bool) : ∀ (l : List A) (l' : List B), l.map f = l'.map g → ∀ (n : ℕ) (a : A) (b : B),
    (l.filter f)[n]? = some a → (l'.filter g)[n]? = some b → ∃ k : ℕ, l[k]? = some a ∧ l'[k]? = some b ∧ f a = true ∧ g b = true
  | [], _, _, n, a, b, h, _ => by simp at h
  | _ :: _, [], _, n, a, b, _, h => by simp at h
  | x :: l, y :: l', e, n, a, b, h, h' => by
    obtain ⟨e1, e2⟩ := List.cons_eq_cons.1 e
    by_cases hx : f x = true
    · have hy : g y = true := e1 ▸ hx
      rw [List.filter_cons_of_pos hx] at h
      rw [List.filter_cons_of_pos hy] at h'
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h h'
        subst h; subst h'
        exact ⟨0, rfl, rfl, hx, hy⟩
      | succ n =>
        obtain ⟨k, h1, h2, h3⟩ := filter_twin f g l l' e2 n a b (by simpa using h) (by simpa using h')
        exact ⟨k + 1, by simpa using h1, by simpa using h2, h3⟩
    · have hy : ¬ g y = true := e1 ▸ hx
      rw [List.filter_cons_of_neg hx] at h
      rw [List.filter_cons_of_neg hy] at h'
      obtain ⟨k, h1, h2, h3⟩ := filter_twin f g l l' e2 n a b h h'
      exact ⟨k + 1, by simpa using h1, by simpa using h2, h3⟩

theorem kinds_chunk {e e' : LocalChartType} (h : SameLocal e e') :
    (e.1.groups.getD e.2.val []).map (isC e.1.key.requests) = (e'.1.groups.getD e'.2.val []).map (isC e'.1.key.requests) := by
  have key (q : LocalChartType) : (q.1.groups.getD q.2.val []).map (isC q.1.key.requests) =
      (blockKinds q).map fun o => (o.map fun r => decide (r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 5)).getD false := by
    unfold blockKinds
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    unfold isC
    simp only [Function.comp]
    cases (mosaicRequests q.1.key.requests)[i]? with
    | none => rfl
    | some r => cases r <;> simp [MosaicRequest.isChunk, requestKind]
  rw [key, key, h.2.1]

theorem local_outer (q : LocalChartType) (l : List SlotRowQuery) :
    (l.map (localRow q)).filterMap outerOf? = (l.filterMap outerOf?).map fun j => ((compiledLayout q.1 q.2).chunks.map (·.val)).idxOf j := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun s _ => ?_
  cases s <;> rfl

theorem chunk_vals (q : LocalChartType) : ((compiledLayout q.1 q.2).chunks.map (·.val)).Nodup :=
  ((List.nodup_finRange _).filter _).map Fin.val_injective

/-- **Chunk number n sits at the same position in both blocks.** -/
theorem same_position {e e' : LocalChartType} (hs : e.1.Separable) (hs' : e'.1.Separable) (h : SameLocal e e') {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}
    (hR : e.1.Realized x P m) (hR' : e'.1.Realized x' P' m') {n : ℕ} {j : Fin e.1.key.schema.chunks} {j' : Fin e'.1.key.schema.chunks} (hj : (compiledLayout e.1 e.2).chunks[n]? = some j) (hj' : (compiledLayout e'.1 e'.2).chunks[n]? = some j') :
    ∃ k i i' : ℕ, (e.1.groups.getD e.2.val [])[k]? = some i ∧ (e'.1.groups.getD e'.2.val [])[k]? = some i' ∧ isC e.1.key.requests i = true ∧ isC e'.1.key.requests i' = true ∧
      j.val = chunkRank (mosaicRequests e.1.key.requests) i ∧ j'.val = chunkRank (mosaicRequests e'.1.key.requests) i' := by
  have hv : ((compiledLayout e.1 e.2).chunks.map (·.val))[n]? = some j.val := by rw [List.getElem?_map, hj]; rfl
  have hv' : ((compiledLayout e'.1 e'.2).chunks.map (·.val))[n]? = some j'.val := by rw [List.getElem?_map, hj']; rfl
  have hm : j.val ∈ (e.1.rows[e.2]).filterMap outerOf? := by
    have := (List.mem_filter.1 (List.mem_of_getElem? hj)).2
    simp only [FiniteChartCode.localChunks, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at this
    exact List.mem_filterMap.2 ⟨_, this, rfl⟩
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hm
  have E := congrArg (List.filterMap outerOf?) h.2.2.1
  rw [local_outer, local_outer] at E
  have idx : ∀ (q : LocalChartType) (v : ℕ), ((compiledLayout q.1 q.2).chunks.map (·.val))[n]? = some v → ((compiledLayout q.1 q.2).chunks.map (·.val)).idxOf v = n := fun q v hv => by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hv
    rw [← h2]; exact (chunk_vals q).idxOf_getElem n h1
  have E1 := congrArg (fun l => l[p]?) E
  simp only [List.getElem?_map, hp, Option.map_some, idx e _ hv] at E1
  obtain ⟨v, hv2, hv3⟩ := Option.map_eq_some_iff.1 E1.symm
  have : v = j'.val := by
    obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hv'
    have h3 := List.getElem_idxOf (x := v) (xs := (compiledLayout e'.1 e'.2).chunks.map (·.val)) (by rw [hv3]; exact h1)
    simp only [hv3] at h3
    rw [← h3, h2]
  subst this
  rw [rows_outer hs hR, List.getElem?_map] at hp
  rw [rows_outer hs' hR', List.getElem?_map] at hv2
  obtain ⟨i, i1, i2⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨i', i1', i2'⟩ := Option.map_eq_some_iff.1 hv2
  obtain ⟨k, k1, k2, k3, k4⟩ := filter_twin _ _ _ _ (kinds_chunk h) p i i' i1 i1'
  exact ⟨k, i, i', k1, k2, k3, k4, i2.symm, i2'.symm⟩

/-- Rows number k which are slices are the same chunk number. -/
theorem row_chunk {e e' : LocalChartType} (h : SameLocal e e') {k j j' : ℕ} (hj : e.1.rows[e.2][k]? = some (.outer j)) (hj' : e'.1.rows[e'.2][k]? = some (.outer j'))
    (hb : ∀ (q : LocalChartType) (i : ℕ), q = e ∨ q = e' → SlotRowQuery.outer i ∈ q.1.rows[q.2] → i < q.1.key.schema.chunks) :
    ∃ (n : ℕ) (a : Fin e.1.key.schema.chunks) (a' : Fin e'.1.key.schema.chunks), (compiledLayout e.1 e.2).chunks[n]? = some a ∧ (compiledLayout e'.1 e'.2).chunks[n]? = some a' ∧ a.val = j ∧ a'.val = j' := by
  have E := congrArg (fun l => l[k]?) h.2.2.1
  simp only [List.getElem?_map, hj, hj', Option.map_some, localRow, Option.some.injEq, SlotRowQuery.outer.injEq] at E
  have key : ∀ (q : LocalChartType) (i : ℕ), q = e ∨ q = e' → SlotRowQuery.outer i ∈ q.1.rows[q.2] →
      ∃ a : Fin q.1.key.schema.chunks, (compiledLayout q.1 q.2).chunks[((compiledLayout q.1 q.2).chunks.map (·.val)).idxOf i]? = some a ∧ a.val = i := fun q i hq hi => by
    have hm : i ∈ (compiledLayout q.1 q.2).chunks.map (·.val) := by
      refine List.mem_map.2 ⟨⟨i, hb q i hq hi⟩, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, rfl⟩
      simp only [FiniteChartCode.localChunks, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact hi
    have h1 := List.getElem?_idxOf hm
    rw [List.getElem?_map] at h1
    exact Option.map_eq_some_iff.1 h1
  obtain ⟨a, a1, a2⟩ := key e j (.inl rfl) (List.mem_of_getElem? hj)
  obtain ⟨a', a1', a2'⟩ := key e' j' (.inr rfl) (List.mem_of_getElem? hj')
  rw [← E] at a1'
  exact ⟨_, a, a', a1, a1', a2, a2'⟩

theorem outer_bound {c : FiniteChartCode} (hs : c.Separable) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) (b : Fin c.blocks) {i : ℕ}
    (hi : SlotRowQuery.outer i ∈ c.rows[b]) : i < c.key.schema.chunks := by
  have h : i ∈ (c.rows[b]).filterMap outerOf? := List.mem_filterMap.2 ⟨_, hi, rfl⟩
  rw [rows_outer hs hR] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨r, h1, h2⟩ := isC_some (List.mem_filter.1 hp).2
  exact rank_bound _ _ h1 h2

end CriticalFK.P2023
#print axioms CriticalFK.P2023.same_position
