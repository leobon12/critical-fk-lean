import CriticalFK.P1298Blocks
import CriticalFK.P1298Words

/-! Retained rows of a block: they are the outer counts of its chunks and both ends of its
sweeps, each once. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1430
open I01

theorem outer_lt (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (j : ℕ)
    (h : SlotRowQuery.outer j ∈ c.rows[b]) : j < c.key.schema.chunks := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
  obtain ⟨k, hk, hq⟩ := List.getElem_of_mem h
  have h1 := compiledProgram_exact c hc.1 x P m hx b ⟨k,hk⟩
  have h0 : c.rows[b][(⟨k,hk⟩ : Fin (c.dim b))] = .outer j := hq
  rw [h0] at h1
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h1
  have h2 := (List.getElem?_eq_some_iff.mp hp).1
  have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length)
    (P562.finiteMosaicPieces_requests x P c.key.requests m)
  simp only [List.filter_map, List.length_map, Function.comp_def] at e
  rw [e] at h2
  exact h2

theorem pieceRows_ends (h k i : ℕ) :
    SlotRowQuery.left i ∈ pieceRows h k ↔ SlotRowQuery.right i ∈ pieceRows h k := by
  unfold pieceRows
  split
  · simp only [List.mem_append]
    split <;> split <;> split <;> simp_all
  · simp

theorem rows_ends (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (i : ℕ) :
    SlotRowQuery.left i ∈ c.rows[b] ↔ SlotRowQuery.right i ∈ c.rows[b] := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he : c.rows[b] =
      ((c.groups[b.val]).flatMap (pieceRows c.key.requests) ++
        transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs
  have hl : SlotRowQuery.left i ∉ transportRows x P c.key.requests m (c.groups[b.val]) :=
    fun h => Bool.noConfusion (P553.transportRows_not_retained _ _ _ _ _ _ h)
  have hr : SlotRowQuery.right i ∉ transportRows x P c.key.requests m (c.groups[b.val]) :=
    fun h => Bool.noConfusion (P553.transportRows_not_retained _ _ _ _ _ _ h)
  rw [he]
  simp only [List.mem_dedup, List.mem_append, hl, hr, or_false, List.mem_flatMap, pieceRows_ends]

theorem mem_sweeps (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ)
    (h : SlotRowQuery.left i ∈ c.rows[b]) : i ∈ (compiledLayout c b).sweeps := by
  simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
  exact ⟨_, h, rfl⟩

/-- Number of retained rows. -/
theorem positions_le (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    (firstPositions c b).length ≤
      (compiledLayout c b).chunks.length + 2 * (compiledLayout c b).sweeps.length := by
  let l := (firstPositions c b).map fun i => c.rows[b][i]
  have hn : l.Nodup := by
    refine List.Nodup.map ?_ ((List.nodup_finRange _).filter _)
    exact List.nodup_iff_injective_getElem.mp (P553.rows_nodup c hc.1 b)
  have hs : l ⊆ (compiledLayout c b).chunks.map (fun j => SlotRowQuery.outer j.val) ++
      ((compiledLayout c b).sweeps.map SlotRowQuery.left ++
        (compiledLayout c b).sweeps.map SlotRowQuery.right) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hr := (List.mem_filter.mp hi).2
    have hm : c.rows[b][i] ∈ c.rows[b] := List.getElem_mem i.isLt
    revert hr hm
    generalize c.rows[b][i] = q
    intro hr hm
    cases q with
    | outer j =>
      refine List.mem_append_left _ (List.mem_map.2 ⟨⟨j, outer_lt c hc b j hm⟩, ?_, rfl⟩)
      exact (P1117.mem_chunks b _).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
    | left i =>
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.2 ⟨i, mem_sweeps c b i hm, rfl⟩))
    | right i =>
      exact List.mem_append_right _ (List.mem_append_right _
        (List.mem_map.2 ⟨i, mem_sweeps c b i ((rows_ends c hc b i).2 hm), rfl⟩))
    | _ => simp [SlotRowQuery.isRetainedCoordinate] at hr
  have h := (List.subperm_of_subset hn hs).length_le
  simp only [l, List.length_map, List.length_append] at h
  omega

theorem find_index {A : Type*} (l : List A) (hn : l.Nodup) (i : Fin l.length)
    (p : Fin l.length → Bool) (hp : ∀ t, p t = true ↔ l[t] = l[i]) :
    (List.finRange l.length).find? p = some i := by
  cases h : (List.finRange l.length).find? p with
  | none =>
    have := List.find?_eq_none.1 h i (List.mem_finRange _)
    exact absurd ((hp i).2 rfl) this
  | some t =>
    have ht := (hp t).1 (List.find?_some h)
    exact congrArg some (List.nodup_iff_injective_getElem.mp hn ht)

/-- The rows of a supported block give both ends of every retained sweep. -/
theorem endpoint_rows (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks)
    (i : Fin (compiledLayout c b).sweeps.length) : ∃ p q : Fin (c.dim b),
    ∀ (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
      (o : Fin (c.dim b) → ℤ),
      o ∈ localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a →
      rawEndpoint a i = (o p, o q) := by
  have hl := P1298.sweep_row c b _ (List.getElem_mem i.isLt)
  have hr := (rows_ends c hc b _).1 hl
  obtain ⟨p, hp, hp'⟩ := List.getElem_of_mem hl
  obtain ⟨q, hq, hq'⟩ := List.getElem_of_mem hr
  have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  have hf := find_index (compiledLayout c b).sweeps hn i
    (fun t => (compiledLayout c b).sweeps[t] = (compiledLayout c b).sweeps[i]) (by simp)
  refine ⟨⟨p,hp⟩, ⟨q,hq⟩, fun a o ho => Prod.ext ?_ ?_⟩
  · refine (ho.2 ⟨p,hp⟩ _ ?_).symm
    change localRetainedRow (compiledLayout c b) a
      (c.rows[b][(⟨p,hp⟩ : Fin (c.dim b))]).kind = _
    rw [show c.rows[b][(⟨p,hp⟩ : Fin (c.dim b))] = _ from hp']
    exact congrArg (Option.map fun i => (rawEndpoint a i).1) hf
  · refine (ho.2 ⟨q,hq⟩ _ ?_).symm
    change localRetainedRow (compiledLayout c b) a
      (c.rows[b][(⟨q,hq⟩ : Fin (c.dim b))]).kind = _
    rw [show c.rows[b][(⟨q,hq⟩ : Fin (c.dim b))] = _ from hq']
    exact congrArg (Option.map fun i => (rawEndpoint a i).2) hf

end CriticalFK.P1430
