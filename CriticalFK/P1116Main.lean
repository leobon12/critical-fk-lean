import CriticalFK.P1116Weights

/-! P1116: positivity of the finite weights of a realized chart (Gap3 of P562). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1116
open I01

theorem jump_event {x : PalmSample} {a : S12.Address} {P : ℝ} {ε : ℚ} {face : Bool}
    {rank j : ℕ} {e} (h : mosaicJump x a P ε face rank = some (j, e)) :
    e ∈ mosaicTrace x a ∧ (face = true → ∃ s runs, e.step = .face s runs) := by
  unfold mosaicJump at h
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨i, hi, e', he, rfl, rfl⟩ := h
  refine ⟨List.mem_of_getElem? he, ?_⟩
  rintro rfl
  have hm := (List.mem_filter.mp (List.mem_of_getElem? hi)).2
  simp only [he, Option.map_some] at hm
  cases hs : e'.step with
  | bridge s k => simp [hs] at hm
  | face s runs => exact ⟨s, runs, rfl⟩

theorem piece_events (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (r : MosaicRequest) :
    ∀ e ∈ (readMosaicPiece x P q m i r).events, Good (e.step, e.child.filling) := by
  intro e he
  cases r with
  | sweep a t u =>
    exact mosaicTrace_good x a e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  | fresh | central | terminal => simp [readMosaicPiece] at he
  | bridge a ε | face a ε | chunk a ε t u =>
    simp only [readMosaicPiece] at he
    split at he
    · simp at he
    next j e' hj =>
      simp only [List.mem_singleton] at he
      subst he
      exact mosaicTrace_good x _ _ (jump_event hj).1

theorem mem_pieces {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P h m) :
    ∃ i r, p = readMosaicPiece x P (mosaicRequests h) m i r := by
  obtain ⟨⟨r, i⟩, _, rfl⟩ := List.mem_map.mp hp
  exact ⟨i, r, rfl⟩

theorem sweep_good (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) :
    ∀ z ∈ actualSweep x P h m i, z.1 = S08.forgetStep z.2.1 ∧ Good z.2 := by
  intro z hz
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
  refine ⟨rfl, ?_⟩
  cases hp : pieceWithSweep (finiteMosaicPieces x P h m) i with
  | none => simp [hp] at he
  | some p =>
    simp only [hp, Option.map_some, Option.getD_some] at he
    obtain ⟨j, r, rfl⟩ := mem_pieces (List.mem_filter.mp (List.mem_of_getElem? hp)).1
    exact piece_events x P _ m j r e he

theorem sweep_length_pos {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) {i : ℕ} (hi : i < c.key.schema.sweeps) :
    0 < (actualSweep x P c.key.requests m i).length := by
  have hl : i < ((finiteMosaicPieces x P c.key.requests m).filter
      (fun p => p.request.isSweep)).length := by
    rw [P562.sweep_count]; exact hi
  have hm := List.mem_filter.mp (List.getElem_mem hl)
  have hv := (hx.1.2.1 _ hm.1).2.2.2
  simp only [actualSweep, pieceWithSweep, List.getElem?_eq_getElem hl, Option.map_some,
    Option.getD_some, List.length_map]
  have hs := hm.2
  revert hv hs
  generalize ((finiteMosaicPieces x P c.key.requests m).filter
    (fun p => p.request.isSweep))[i] = p
  intro hv hs
  cases hr : p.request <;> simp only [hr, MosaicRequest.isSweep, Bool.false_eq_true] at hs hv
  omega

theorem chunk_outer_pos {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P h m) (hc : p.request.isChunk = true)
    (hv : p.Valid P (mosaicRequests h) m) : 0 < p.outerCount := by
  obtain ⟨i, r, rfl⟩ := mem_pieces hp
  have hr := P562.readMosaicPiece_request x P (mosaicRequests h) m i r
  have hv := hv.2.2.2
  rw [hr] at hc
  unfold MosaicPiece.outerCount
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u => rw [hr] at hv; exact Nat.sub_pos_of_lt hv.2.2.2.2.2.2.1
  | chunk a ε t u => rw [hr] at hv; exact Nat.sub_pos_of_lt hv.2.2.2.2.2.2.2.1
  | face a ε =>
    rw [hr] at hv
    have hl := hv.2
    have hg := piece_events x P (mosaicRequests h) m i (.face a ε)
    simp only [readMosaicPiece] at hl hg ⊢
    split at hl
    · simp at hl
    next j e hj =>
      obtain ⟨s, runs, hs⟩ := (jump_event hj).2 rfl
      have := (hg e (by simp [hj])).2 s runs hs
      simpa [hj, hs] using this

theorem filter_take_lt {α : Type*} (p : α → Bool) (l : List α) {j : ℕ} (hl : j < l.length)
    (h : p l[j] = true) : ((l.take j).filter p).length < (l.filter p).length := by
  have e : l.filter p = (l.take j).filter p ++ (l.drop j).filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [e, List.drop_eq_getElem_cons hl, List.filter_cons_of_pos h]
  simp

theorem layout_sweep_lt {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {i : ℕ}
    (hi : i ∈ (compiledLayout c b).sweeps) : i < c.key.schema.sweeps := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap] at hi
  obtain ⟨q, hq, he⟩ := hi
  have hq' : q = .left i := by
    cases q <;> simp_all
  subst hq'
  have hrows := congrArg FiniteChartCode.rows hx.2
  have hb : c.rows[b] ∈ (finiteChartCode x P c.key.requests m c.groups).rows :=
    hrows.symm ▸ (List.getElem_mem _ : c.rows[b] ∈ c.rows)
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hb
  rw [← hg, List.mem_dedup, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hq
    unfold pieceRows at hj
    split at hj
    next r hr =>
      have hs : r.isSweep = true ∧ i = sweepRank (mosaicRequests c.key.requests) j := by
        by_cases h1 : r.isChunk = true <;> by_cases h2 : r.isSweep = true <;>
          by_cases h3 : retainedTerminal c.key.requests j = true <;>
          simp_all
      obtain ⟨hs, rfl⟩ := hs
      obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hr
      exact filter_take_lt _ _ hl hs
    next => simp at hj
  · simp only [transportRows, List.mem_flatMap] at hq
    obtain ⟨_, _, _, _, _, _, hq⟩ := hq
    simp at hq

theorem chunk_count (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    ((finiteMosaicPieces x P h m).filter (fun p => p.request.isChunk)).length =
      ((mosaicRequests h).filter MosaicRequest.isChunk).length := by
  have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length)
    (P562.finiteMosaicPieces_requests x P h m)
  simpa only [List.filter_map, List.length_map, Function.comp_def] using e

/-- The count of a chunk is positive and equals the length of its run word. -/
theorem chunk_weight_pos {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (j : Fin c.key.schema.chunks) :
    0 < S13.positiveCountMass P (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        j.val).map (·.outerCount)).getD 0) *
      S13.chunkMass (((pieceWithChunk (finiteMosaicPieces x P c.key.requests m)
        j.val).map (·.outerCount)).getD 0) (actualChunkRuns x P c.key.requests m j.val) := by
  have hl : j.val < ((finiteMosaicPieces x P c.key.requests m).filter
      (fun p => p.request.isChunk)).length := by
    rw [chunk_count]; exact j.isLt
  have hm := List.mem_filter.mp (List.getElem_mem hl)
  have hp := chunk_outer_pos hm.1 hm.2 (hx.1.2.1 _ hm.1)
  have he : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j.val =
      some _ := List.getElem?_eq_getElem hl
  simp only [actualChunkRuns, he, Option.map_some, Option.getD_some]
  exact ENNReal.mul_pos (count_pos P hp).ne' (chunk_pos _ _ (by simp)).ne'

/-- Gap3 of the plan of P562; neither separability nor `1 < P` is needed. -/
theorem Gap3_of : P562.Gap3 := by
  intro c x P m _ hx _
  refine ⟨fun b => ?_, fun b i => terminal_pos _, fun i => ?_⟩
  · unfold S13.rawReferenceMass
    apply ENNReal.mul_pos
    · refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
      · exact (count_pos _ (sweep_length_pos hx
          (layout_sweep_lt hx b (List.getElem_mem i.isLt)))).ne'
      · refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
        obtain ⟨h1, h2⟩ := sweep_good x P c.key.requests m _ _
          (List.getElem_mem (l := actualSweep x P c.key.requests m
            (compiledLayout c b).sweeps[i]) k.isLt)
        change ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde
          ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k.val]).1) *
          stepDecorationMass
          ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k.val]).1
          ((actualSweep x P c.key.requests m (compiledLayout c b).sweeps[i])[k.val]).2 ≠ 0
        erw [h1]
        exact mul_ne_zero (move_pos h2.2).ne' (decoration_pos h2).ne'
    · exact Finset.prod_ne_zero_iff.mpr fun j _ =>
        (chunk_weight_pos hx (compiledLayout c b).chunks[j]).ne'
  · unfold P562.wordMass
    apply ENNReal.mul_pos
    · rw [List.length_map]
      exact (count_pos _ (sweep_length_pos hx i.isLt)).ne'
    · apply List.prod_ne_zero
      intro h0
      obtain ⟨a, ha, h0⟩ := List.mem_map.mp h0
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha
      obtain ⟨h1, h2⟩ := sweep_good x P c.key.requests m i.val z hz
      rw [h1] at h0
      exact (move_pos h2.2).ne' h0

end CriticalFK.P1116
