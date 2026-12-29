import CriticalFK.P2070Transfer
import CriticalFK.P865Rows
import CriticalFK.P1805
import CriticalFK.P866Plan

/-! P2070: the atoms of the common expressions (chunks, sweeps, bridges, sources), and the rows which count one piece (`size_twin`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P865
open P1995 (SameForm SameRequest)
open P866 (Row freshAt sourceAt)

variable {c c' : FiniteChartCode} {i : ℕ} {r r' : MosaicRequest}

theorem coords_same (hf : SameForm (reqs c) (reqs c')) (h : (reqs c)[i]? = some r) (h' : (reqs c')[i]? = some r') {k : S12.CoordinateKey} (hk : k ∈ requestCoordinates (reqs c) i r)
    (hn : ∀ b n, k ≠ .freshMark b n) : k ∈ requestCoordinates (reqs c') i r' := by
  have e1 := chunkRank_same hf i
  have e2 : sweepRank (reqs c') i = sweepRank (reqs c) i := filter_length (form_map hf MosaicRequest.isSweep fun _ _ => SR.sweep) i
  have h3 := (hf.form i _ _ h h').1
  cases r <;> cases r' <;> first | exact h3.elim | (simp only [requestCoordinates, List.mem_singleton] at hk ⊢; exact (hn _ _ hk).elim) | (simp only [requestCoordinates, e1, e2] at hk ⊢; exact hk)

/-- Direct coordinates. -/
theorem tw_key (hf : SameForm (reqs c) (reqs c')) (h : (reqs c)[i]? = some r) (h' : (reqs c')[i]? = some r') {k : S12.CoordinateKey} (hk : k ∈ requestCoordinates (reqs c) i r)
    (hn : ∀ b n, k ≠ .freshMark b n) : TwinOn c c' (fun x P m => mosaicFirstValue x P c.key.requests m k) fun x P m => mosaicFirstValue x P c'.key.requests m k := by
  refine TwinOn.key (P881.key_mem h hk hn) (P881.key_mem h' (coords_same hf h h' hk hn) hn) ?_ (fun x P m _ j e => ?_) fun x P m _ j e => ?_
  · cases k <;> first | rfl | exact absurd rfl (hn _ _)
  · simp only [chartCoordinates]; rw [e]; cases k <;> first | rfl | exact absurd rfl (hn _ _)
  · simp only [chartCoordinates]; rw [e]; cases k <;> first | rfl | exact absurd rfl (hn _ _)

theorem tw_outer (hf : SameForm (reqs c) (reqs c')) (h : (reqs c)[i]? = some r) (h' : (reqs c')[i]? = some r') (hr : r.isChunk = true) :
    TwinOn c c' (fun x P m => outerAt x P m (reqs c) i) fun x P m => outerAt x P m (reqs c') i := by
  have hr' : r'.isChunk = true := by rw [SR.chunk (hf.form i _ _ h h').1]; exact hr
  refine (tw_key hf h h' (k := .outer (chunkRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isChunk, requestCoordinates]) (by simp)).congr (fun x P m _ => ?_) fun x P m _ => ?_
  · simp [mosaicFirstValue, outer_value h hr, outerAt, pieceAt, h]
  · rw [← chunkRank_same hf]; simp [mosaicFirstValue, outer_value h' hr', outerAt, pieceAt, h']

theorem tw_inner (hf : SameForm (reqs c) (reqs c')) (h : (reqs c)[i]? = some r) (h' : (reqs c')[i]? = some r') (hr : r.isChunk = true) :
    TwinOn c c' (fun x P m => innerAt x P m (reqs c) i) fun x P m => innerAt x P m (reqs c') i := by
  have hr' : r'.isChunk = true := by rw [SR.chunk (hf.form i _ _ h h').1]; exact hr
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks := (List.getElem?_eq_some_iff.mp (filter_get MosaicRequest.isChunk _ h hr)).1
  have hlt' : chunkRank (reqs c') i < c'.key.schema.chunks := (List.getElem?_eq_some_iff.mp (filter_get MosaicRequest.isChunk _ h' hr')).1
  have hd : TwinOn c c' _ _ := TwinOn.discrepancy (i := ⟨_, hlt⟩) (i' := ⟨_, hlt'⟩) (chunkRank_same hf i).symm
  refine (hd.add (tw_outer hf h h' hr)).congr (fun x P m _ => ?_) fun x P m _ => ?_
  · change _ = (mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩) + _
    simp only [mosaicInner, mosaicOuter, outer_value h hr, innerAt, outerAt, pieceAt, h, Option.map_some, Option.getD_some]
    ring
  · change _ = (mosaicInner x P c'.key.requests m ⟨_, hlt'⟩ - mosaicOuter x P c'.key.requests m ⟨_, hlt'⟩) + _
    simp only [mosaicInner, mosaicOuter, outer_value h' hr', innerAt, outerAt, pieceAt, h', Option.map_some, Option.getD_some]
    ring

theorem tw_sides (hf : SameForm (reqs c) (reqs c')) (h : (reqs c)[i]? = some r) (h' : (reqs c')[i]? = some r') (hr : r.isSweep = true) :
    TwinOn c c' (fun x P m => (readMosaicPiece x P (reqs c) m i r).sideChange.1) (fun x P m => (readMosaicPiece x P (reqs c') m i r').sideChange.1) ∧
    TwinOn c c' (fun x P m => (readMosaicPiece x P (reqs c) m i r).sideChange.2) fun x P m => (readMosaicPiece x P (reqs c') m i r').sideChange.2 := by
  have hr' : r'.isSweep = true := by rw [SR.sweep (hf.form i _ _ h h').1]; exact hr
  have e2 : sweepRank (reqs c') i = sweepRank (reqs c) i := filter_length (form_map hf MosaicRequest.isSweep fun _ _ => SR.sweep) i
  constructor
  · refine (tw_key hf h h' (k := .sweepLeft (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates]) (by simp)).congr (fun x P m _ => ?_) fun x P m _ => ?_
    · simp [mosaicFirstValue, sweep_value h hr]
    · rw [← e2]; simp [mosaicFirstValue, sweep_value h' hr']
  · refine (tw_key hf h h' (k := .sweepRight (sweepRank (reqs c) i)) (by cases r <;> simp_all [MosaicRequest.isSweep, requestCoordinates]) (by simp)).congr (fun x P m _ => ?_) fun x P m _ => ?_
    · simp [mosaicFirstValue, sweep_value h hr]
    · rw [← e2]; simp [mosaicFirstValue, sweep_value h' hr']

theorem tw_bridge (hf : SameForm (reqs c) (reqs c')) {n n' ε ε'} (h : (reqs c)[i]? = some (.bridge n ε)) (h' : (reqs c')[i]? = some (.bridge n' ε')) :
    TwinOn c c' (fun x P m => cutAt x P m c.key.requests i) fun x P m => cutAt x P m c'.key.requests i :=
  tw_key hf h h' (by simp [requestCoordinates]) (by simp)

/-- The source of a caller which has its mark in both keys. -/
theorem tw_source {a a' : S12.Address} (h : Mate c c' a a') (h1 : S12.CoordinateKey.freshMark (Encodable.encode a) 0 ∈ c.key.schema.first)
    (h2 : S12.CoordinateKey.freshMark (Encodable.encode a') 0 ∈ c'.key.schema.first) : TwinOn c c' (fun x _ _ => sourceAt x a) fun x _ _ => sourceAt x a' := by
  refine TwinOn.key h1 h2 ⟨rfl, rfl, a, a', h, rfl, rfl⟩ (fun x P m _ j e => ?_) fun x P m _ j e => ?_
  · simp only [chartCoordinates]; rw [e]
    simp only [Encodable.encodek, Option.getD_some, birthMarkValue, sourceAt]
    cases mosaicCaller x a <;> rfl
  · simp only [chartCoordinates]; rw [e]
    simp only [Encodable.encodek, Option.getD_some, birthMarkValue, sourceAt]
    cases mosaicCaller x a' <;> rfl

/-- A row which is no transport belongs to one piece. -/
theorem piece_row {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {b : Fin c.blocks} {q : SlotRowQuery} (hq : q ∈ c.rows[b])
    (hn : ∀ s t rev k, q ≠ .transport s t rev k ∧ q ≠ .threshold s t rev k) : ∃ j, q ∈ pieceRows c.key.requests j := by
  have h1 : c.rows[b] ∈ c.rows := List.getElem_mem _
  generalize c.rows[b] = l at h1 hq
  have h3 := congrArg FiniteChartCode.rows hx.2
  rw [← h3] at h1
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp h1
  rcases List.mem_append.mp (List.mem_dedup.mp hq) with h | h
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
    exact ⟨j, hj⟩
  · obtain ⟨s, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨t, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨k, -, h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact (h.elim (hn s t _ k).1 (hn s t _ k).2).elim

/-- **The rows of one piece**, except for the size of a terminal. -/
theorem size_twin (hf : SameForm (reqs c) (reqs c')) {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {b : Fin c.blocks} {q : SlotRowQuery} (hq : q ∈ c.rows[b])
    (hn : ∀ s t rev k, q ≠ .transport s t rev k ∧ q ≠ .threshold s t rev k) (ht : ∀ j, q ≠ .terminal j) :
    ∃ e e', SameExpr (Col c c') e e' ∧ RowCompiles c q e ∧ RowCompiles c' q e' := by
  obtain ⟨j, h⟩ := piece_row hx hq hn
  unfold pieceRows at h
  cases hr : (mosaicRequests c.key.requests)[j]? with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    obtain ⟨r', hr', h2, -⟩ := form_get hf hr
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · split_ifs at h with hc
      · rw [List.mem_singleton.mp h]
        obtain ⟨e, e', h0, k1, k2⟩ := tw_outer hf hr hr' hc
        refine ⟨e, e', h0, fun x P m hR => ?_, fun x P m hR => ?_⟩
        · rw [← k1 x P m hR]
          simp [slotRowValue, outer_value hr hc, outerAt, pieceAt, hr]
        · rw [← k2 x P m hR, show chunkRank (mosaicRequests c.key.requests) j = chunkRank (mosaicRequests c'.key.requests) j from (chunkRank_same hf j).symm]
          simp [slotRowValue, outer_value hr' (by rw [SR.chunk h2]; exact hc), outerAt, pieceAt, hr']
      · cases h
    · split_ifs at h with hc
      · obtain ⟨⟨e, e', h0, k1, k2⟩, u, u', g0, l1, l2⟩ := tw_sides hf hr hr' hc
        have e2 : sweepRank (mosaicRequests c.key.requests) j = sweepRank (mosaicRequests c'.key.requests) j :=
          (filter_length (form_map hf MosaicRequest.isSweep fun _ _ => SR.sweep) j).symm
        have hc' : r'.isSweep = true := by rw [SR.sweep h2]; exact hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · rw [h]
          refine ⟨e, e', h0, fun x P m hR => ?_, fun x P m hR => ?_⟩
          · rw [← k1 x P m hR]; simp [slotRowValue, sweep_value hr hc]
          · rw [← k2 x P m hR, e2]; simp [slotRowValue, sweep_value hr' hc']
        · rw [h]
          refine ⟨u, u', g0, fun x P m hR => ?_, fun x P m hR => ?_⟩
          · rw [← l1 x P m hR]; simp [slotRowValue, sweep_value hr hc]
          · rw [← l2 x P m hR, e2]; simp [slotRowValue, sweep_value hr' hc']
      · cases h
    · split_ifs at h with hc
      · exact (ht _ (List.mem_singleton.mp h)).elim
      · cases h

end CriticalFK.P2070
