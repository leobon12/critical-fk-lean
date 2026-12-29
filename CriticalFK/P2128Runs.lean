import CriticalFK.P2128Data

/-! P2128: the runs of a slice are the same in two scenes with the same data (`data_chunk`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 P1856 P2051 P2138
variable {S S' : Scene}

theorem same_place {e e' : LocalChartType} (hs : e.1.Separable) (hs' : e'.1.Separable) (h : SameLocal e e') {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}
    (hR : e.1.Realized x P m) (hR' : e'.1.Realized x' P' m') (n : ℕ) (j : Fin e.1.key.schema.chunks) (j' : Fin e'.1.key.schema.chunks) (hj : (compiledLayout e.1 e.2).chunks[n]? = some j)
    (hj' : (compiledLayout e'.1 e'.2).chunks[n]? = some j') : ∃ k i i' : ℕ, (e.1.groups.getD e.2.val [])[k]? = some i ∧ (e'.1.groups.getD e'.2.val [])[k]? = some i' ∧
      P2153.isC e.1.key.requests i = true ∧ P2153.isC e'.1.key.requests i' = true ∧
      j.val = chunkRank (mosaicRequests e.1.key.requests) i ∧ j'.val = chunkRank (mosaicRequests e'.1.key.requests) i' := P2023.same_position hs hs' h hR hR' hj hj'

/-- The slices at the place k have the same number n in both raw blocks. -/
theorem chunk_index (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) {k i i' : ℕ} {r} (h1 : member S k = some i) (h1' : member S' k = some i')
    (h2 : (mosaicRequests S.code.key.requests)[i]? = some r) (hc : r.isChunk = true) :
    ∃ (n : ℕ) (c : Fin S.code.key.schema.chunks) (c' : Fin S'.code.key.schema.chunks), (compiledLayout S.code S.block).chunks[n]? = some c ∧ (compiledLayout S'.code S'.block).chunks[n]? = some c' ∧
      c.val = chunkRank (mosaicRequests S.code.key.requests) i ∧ c'.val = chunkRank (mosaicRequests S'.code.key.requests) i' := by
  have hT := same_type h
  have key := @same_place ⟨S.code,S.block⟩ ⟨S'.code,S'.block⟩
  have hm : SlotRowQuery.outer (chunkRank (mosaicRequests S.code.key.requests) i) ∈ S.code.rows[S.block] := by
    have h4 : chunkRank (mosaicRequests S.code.key.requests) i ∈ (S.code.rows[S.block]).filterMap P2023.outerOf? := by
      rw [P2023.rows_outer hF.1.1 hF.2 S.block]
      refine List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_of_getElem? h1, ?_⟩, rfl⟩
      unfold P2153.isC; rw [h2]; exact hc
    obtain ⟨q, h5, h6⟩ := List.mem_filterMap.1 h4
    cases q <;> simp only [P2023.outerOf?, reduceCtorEq, Option.some.injEq] at h6
    rwa [← h6]
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨j', hq'⟩ : ∃ j', S'.code.rows[S'.block][q]? = some (.outer j') := by
    have h4 := congrArg (fun l => l[q]?) (rows_of hT)
    simp only [List.getElem?_map, hq, Option.map_some] at h4
    obtain ⟨s, h5, h6⟩ := Option.map_eq_some_iff.1 h4.symm
    cases s <;> simp only [localRow, reduceCtorEq] at h6
    exact ⟨_, h5⟩
  have hb : ∀ (q : LocalChartType) (i : ℕ), q = ⟨S.code,S.block⟩ ∨ q = ⟨S'.code,S'.block⟩ → SlotRowQuery.outer i ∈ q.1.rows[q.2] → i < q.1.key.schema.chunks := by
    intro q i hq hi
    rcases hq with e | e
    · subst e; exact outer_bound S hF hi
    · subst e; exact outer_bound S' hF' hi
  obtain ⟨n, c, c', n1, n2, n3, n4⟩ := P2023.row_chunk hT hq hq' hb
  obtain ⟨l, i₁, i₁', m1, m2, m3, m4, m5, m6⟩ := key hF.1.1 hF'.1.1 hT hF.2 hF'.2 n c c' n1 n2
  obtain rfl : i₁ = i := by
    obtain ⟨s, h4, h5⟩ := P2153.isC_some m3
    have e : chunkRank (mosaicRequests S.code.key.requests) i = chunkRank (mosaicRequests S.code.key.requests) i₁ := n3.symm.trans m5
    rcases lt_trichotomy i i₁ with k | k | k
    · exact absurd e (P2153.rank_lt _ _ h2 hc k).ne
    · exact k.symm
    · exact absurd e (P2153.rank_lt _ _ h4 h5 k).ne'
  have e1 : k = l := member_one hF h1 m1
  have e2 : i₁' = i' := Option.some.inj (m2.symm.trans (e1 ▸ h1'))
  exact ⟨n, c, c', n1, n2, m5, e2 ▸ m6⟩

/-- **The runs of a slice.** -/
theorem data_chunk (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) {k : ℕ} {r r'} (hr : request S k = some r) (hr' : request S' k = some r') (hc : r.isChunk = true) (hc' : r'.isChunk = true)
    {p p'} (hp : S.piece k = some p) (hp' : S'.piece k = some p') : (p.outerCount,runsOf p) = (p'.outerCount,runsOf p') := by
  obtain ⟨i, h1, h2, h3⟩ := piece_read hr
  obtain ⟨i', h1', h2', h3'⟩ := piece_read hr'
  obtain ⟨n, c, c', n1, n2, n3, n4⟩ := chunk_index hF hF' h h1 h1' h2 hc
  have e1 := read_runs h2 hc n1 n3 (Option.some.inj (hp.symm.trans h3))
  have e2 := read_runs h2' hc' n2 n4 (Option.some.inj (hp'.symm.trans h3'))
  have e3 : (S.data.2.2.1)[n]? = (S'.data.2.2.1)[n]? := congrArg (fun d : Data => (d.2.2.1)[n]?) h
  exact Option.some.inj (e1.symm.trans (e3.trans e2))
end CriticalFK.P2128
#print axioms CriticalFK.P2128.data_chunk
