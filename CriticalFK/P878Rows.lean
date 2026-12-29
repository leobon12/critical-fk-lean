import CriticalFK.P878Defs

/-! P878: bookkeeping of rows, groups and keys, and the images of the unit vectors. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P878
open I01

theorem group_rows {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) :
    c.rows[b] = ((c.groups[b.val]?.getD []).flatMap (pieceRows c.key.requests) ++
      transportRows x P c.key.requests m (c.groups[b.val]?.getD [])).dedup := by
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he := congrArg (fun rows => rows[b.val]?) hs
  simp only [List.getElem?_eq_getElem b.isLt, List.getElem?_map,
    List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] at he
  rw [List.getElem?_eq_getElem hb, Option.getD_some]
  exact he

theorem port_group {g : List ℕ} {o : Bool} {s : BoundaryPort}
    (h : s ∈ g.flatMap (piecePorts · o)) : s.1 ∈ g := by
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.mp h
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact hi

theorem transport_group {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {g : List ℕ}
    {q : SlotRowQuery} (hq : q ∈ transportRows x P h m g) :
    ∃ s t rev r, s.1 ∈ g ∧ (q = .transport s t rev r ∨ q = .threshold s t rev r) := by
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨t, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, _, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  exact ⟨s, t, _, r, port_group hs, hq⟩

/-- Where a row of a piece comes from. -/
theorem pieceRows_cases {h i : ℕ} {q : SlotRowQuery} (hq : q ∈ pieceRows h i) :
    ∃ a, (mosaicRequests h)[i]? = some a ∧
      ((q = .outer (chunkRank (mosaicRequests h) i) ∧ a.isChunk = true) ∨
       ((q = .left (sweepRank (mosaicRequests h) i) ∨
          q = .right (sweepRank (mosaicRequests h) i)) ∧ a.isSweep = true) ∨
       q = .terminal i) := by
  unfold pieceRows at hq
  split at hq
  · rename_i a ha
    refine ⟨a, ha, ?_⟩
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · split at hq
      · rename_i hc; simp only [List.mem_singleton] at hq; exact .inl ⟨hq, hc⟩
      · simp at hq
    · split at hq
      · rename_i hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        exact .inr (.inl ⟨hq, hc⟩)
      · simp at hq
    · split at hq
      · simp only [List.mem_singleton] at hq; exact .inr (.inr hq)
      · simp at hq
  · simp at hq

theorem piece_exists {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ}
    {a : MosaicRequest} (ha : (mosaicRequests h)[i]? = some a) :
    ∃ p, mosaicPieceAt x P h m i = some p ∧ p.request = a := by
  refine ⟨readMosaicPiece x P (mosaicRequests h) m i a, ?_, ?_⟩
  · simp [mosaicPieceAt, finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, ha]
  · cases a <;> simp only [readMosaicPiece] <;> split <;> rfl

theorem piece_request {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i : ℕ}
    {p : MosaicPiece x} (hp : mosaicPieceAt x P h m i = some p) :
    (mosaicRequests h)[i]? = some p.request := by
  unfold mosaicPieceAt finiteMosaicPieces at hp
  rw [List.getElem?_map, List.getElem?_zipIdx] at hp
  cases ha : (mosaicRequests h)[i]? with
  | none => simp [ha] at hp
  | some a =>
    obtain ⟨p', hp', hr⟩ := piece_exists (x := x) (P := P) (m := m) ha
    have : p' = p := by
      unfold mosaicPieceAt finiteMosaicPieces at hp'
      rw [List.getElem?_map, List.getElem?_zipIdx] at hp'
      exact Option.some.inj (hp'.symm.trans hp)
    rw [← this, hr]

theorem rank_injective {q : MosaicRequests} (f : MosaicRequest → Bool) {i i' : ℕ}
    {a a' : MosaicRequest} (ha : q[i]? = some a) (ha' : q[i']? = some a')
    (hf : f a = true) (hf' : f a' = true)
    (h : ((q.take i).filter f).length = ((q.take i').filter f).length) : i = i' := by
  have key : ∀ {i i' : ℕ} {a : MosaicRequest}, q[i]? = some a → f a = true → i < i' →
      ((q.take i).filter f).length < ((q.take i').filter f).length := by
    intro i i' a ha hf hi
    have hsub : List.Sublist ((q.take (i+1)).filter f) ((q.take i').filter f) :=
      (List.take_sublist_take_left (by omega)).filter f
    have hs : q.take (i+1) = q.take i ++ [a] := by rw [List.take_add_one, ha]; rfl
    have := hsub.length_le
    rw [hs, List.filter_append] at this
    simp [hf] at this
    omega
  rcases lt_trichotomy i i' with hi | hi | hi
  · exact absurd h (key ha hf hi).ne
  · exact hi
  · exact absurd h (key ha' hf' hi).ne'

theorem outer_group {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {i : ℕ} {a : MosaicRequest}
    (ha : (mosaicRequests c.key.requests)[i]? = some a) (hc : a.isChunk = true)
    (h : SlotRowQuery.outer (chunkRank (mosaicRequests c.key.requests) i) ∈ c.rows[b]) :
    i ∈ c.groups[b.val]?.getD [] := by
  rw [group_rows hx b, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨i', hi', h⟩ := List.mem_flatMap.mp h
    obtain ⟨a', ha', h⟩ := pieceRows_cases h
    rcases h with ⟨h, hc'⟩ | ⟨h | h, _⟩ | h
    · injection h with h
      rwa [rank_injective _ ha ha' hc hc' h]
    all_goals simp at h
  · obtain ⟨s, t, rev, r, _, h | h⟩ := transport_group h <;> simp at h

theorem transport_source_group {c : FiniteChartCode} {x : PalmSample} {P : ℝ}
    {m : MosaicMarks} (hx : c.Realized x P m) (b : Fin c.blocks) {s t rev r}
    (h : SlotRowQuery.transport s t rev r ∈ c.rows[b] ∨
      SlotRowQuery.threshold s t rev r ∈ c.rows[b]) : s.1 ∈ c.groups[b.val]?.getD [] := by
  rw [group_rows hx b, List.mem_dedup, List.mem_append, List.mem_dedup, List.mem_append] at h
  rcases h with (h | h) | (h | h)
  · obtain ⟨i', hi', h⟩ := List.mem_flatMap.mp h
    obtain ⟨a', ha', h⟩ := pieceRows_cases h
    simp at h
  · obtain ⟨s', t', rev', r', hs, h | h⟩ := transport_group h
    · cases h; exact hs
    · simp at h
  · obtain ⟨i', hi', h⟩ := List.mem_flatMap.mp h
    obtain ⟨a', ha', h⟩ := pieceRows_cases h
    simp at h
  · obtain ⟨s', t', rev', r', hs, h | h⟩ := transport_group h
    · simp at h
    · cases h; exact hs

theorem terminal_piece {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {t : ℕ}
    (h : SlotRowQuery.terminal t ∈ c.rows[b]) :
    ∃ p, mosaicPieceAt x P c.key.requests m t = some p := by
  rw [group_rows hx b, List.mem_dedup, List.mem_append] at h
  rcases h with h | h
  · obtain ⟨i', hi', h⟩ := List.mem_flatMap.mp h
    obtain ⟨a', ha', h⟩ := pieceRows_cases h
    rcases h with ⟨h, _⟩ | ⟨h | h, _⟩ | h
    · simp at h
    · simp at h
    · simp at h
    · injection h with h
      subst h
      obtain ⟨p, hp, _⟩ := piece_exists (x := x) (P := P) (m := m) ha'
      exact ⟨p, hp⟩
  · obtain ⟨s, t', rev, r, _, h | h⟩ := transport_group h <;> simp at h

theorem adjacent_requests {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {i i' : ℕ}
    (H : Adjacent x P h m i i') : ∃ a a', (mosaicRequests h)[i]? = some a ∧
      (mosaicRequests h)[i']? = some a' ∧ a.isChunk = true ∧ a'.isChunk = true := by
  obtain ⟨p, p', hp, hp', ⟨a, ε, t, u, ε', t', u', h₁, h₂⟩, _⟩ := H
  exact ⟨_, _, piece_request hp, piece_request hp', by rw [h₁]; rfl, by rw [h₂]; rfl⟩

/-- The difference of two adjacent chunks is seen only by blocks which keep one of them. -/
theorem adjacent_seen {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) {N} (hN : ColumnsAt c x P m N) {i i' : ℕ}
    (H : Adjacent x P c.key.requests m i i') (b : Fin c.blocks)
    (hb : N (outerVec c i - outerVec c i') b ≠ 0) :
    i ∈ c.groups[b.val]?.getD [] ∨ i' ∈ c.groups[b.val]?.getD [] := by
  obtain ⟨a, a', ha, ha', hc, hc'⟩ := adjacent_requests H
  obtain ⟨l, hl⟩ : ∃ l, N (outerVec c i - outerVec c i') b l ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  have hm : c.rows[b][l] ∈ c.rows[b] := List.getElem_mem l.isLt
  have hr := hN b l
  set φ := (LinearMap.proj l).comp ((LinearMap.proj b).comp N) with hφ
  have hl' : φ (outerVec c i - outerVec c i') ≠ 0 := hl
  generalize c.rows[b][l] = q at hm hr
  cases q with
  | outer j =>
    rw [map_sub, outerVec, outerVec, hr, hr] at hl'
    by_cases h₁ : chunkRank (mosaicRequests c.key.requests) i = j
    · subst h₁; exact .inl (outer_group hx b ha hc hm)
    · by_cases h₂ : chunkRank (mosaicRequests c.key.requests) i' = j
      · subst h₂; exact .inr (outer_group hx b ha' hc' hm)
      · simp [h₁, h₂] at hl'
  | left j => rw [map_sub, outerVec, outerVec, hr, hr] at hl'; simp at hl'
  | right j => rw [map_sub, outerVec, outerVec, hr, hr] at hl'; simp at hl'
  | terminal t =>
    obtain ⟨p, hp⟩ := terminal_piece hx b hm
    exact absurd ((hr p hp).2.2 i i' H) hl'
  | transport s t rev r =>
    obtain ⟨τ, _, n, _, _, _, h⟩ := hr
    rw [h i i' H] at hl'
    by_cases hs : s.1 = i'
    · exact .inr (hs ▸ transport_source_group hx b (.inl hm))
    · simp [hs] at hl'
  | threshold s t rev r =>
    obtain ⟨τ, _, n, _, _, _, h⟩ := hr
    rw [h i i' H] at hl'
    by_cases hs : s.1 = i'
    · exact .inr (hs ▸ transport_source_group hx b (.inr hm))
    · simp [hs] at hl'

#print axioms adjacent_seen

end CriticalFK.P878
