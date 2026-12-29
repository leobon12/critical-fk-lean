import CriticalFK.P1302Coset
import CriticalFK.P1302Numer

/-! P1302: the retained rows of one block are independent coordinates of its lattice; hence the
size of the completion normalizer. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

abbrev RetainedItem (c : FiniteChartCode) (b : Fin c.blocks) :=
  (Fin (compiledLayout c b).sweeps.length ⊕ Fin (compiledLayout c b).sweeps.length) ⊕
    Fin (compiledLayout c b).chunks.length

def itemRow (c : FiniteChartCode) (b : Fin c.blocks) : RetainedItem c b → SlotRowQuery
  | .inl (.inl i) => .left (compiledLayout c b).sweeps[i]
  | .inl (.inr i) => .right (compiledLayout c b).sweeps[i]
  | .inr i => .outer (compiledLayout c b).chunks[i].val

theorem itemRow_injective (c : FiniteChartCode) (b : Fin c.blocks) :
    Function.Injective (itemRow c b) := by
  have h1 : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
  have h2 : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
  rintro ((i | i) | i) ((j | j) | j) h <;> simp only [itemRow, reduceCtorEq, SlotRowQuery.left.injEq,
    SlotRowQuery.right.injEq, SlotRowQuery.outer.injEq] at h
  · rw [Fin.ext (h1.getElem_inj_iff.mp h)]
  · rw [Fin.ext (h1.getElem_inj_iff.mp h)]
  · rw [Fin.ext (h2.getElem_inj_iff.mp (Fin.ext h))]

theorem itemRow_retained (c : FiniteChartCode) (b : Fin c.blocks) (i : RetainedItem c b) :
    (itemRow c b i).isRetainedCoordinate = true := by
  rcases i with (i | i) | i <;> rfl

/-- In a realized chart the two rows of a sweep come together. -/
theorem right_mem {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) {i : ℕ} (h : SlotRowQuery.left i ∈ c.rows[b]) :
    SlotRowQuery.right i ∈ c.rows[b] := by
  have hrows := congrArg FiniteChartCode.rows hx.2
  have hb : c.rows[b] ∈ (finiteChartCode x P c.key.requests m c.groups).rows :=
    hrows.symm ▸ (List.getElem_mem _ : c.rows[b] ∈ c.rows)
  obtain ⟨g, _, hg⟩ := List.mem_map.mp hb
  rw [← hg, List.mem_dedup, List.mem_append] at h ⊢
  rcases h with h | h
  · left
    obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp h
    refine List.mem_flatMap.mpr ⟨j, hj, ?_⟩
    unfold pieceRows at hq ⊢
    split at hq
    next r hr =>
      by_cases h1 : r.isChunk = true <;> by_cases h2 : r.isSweep = true <;>
        by_cases h3 : retainedTerminal c.key.requests j = true <;> simp_all
    next => simp at hq
  · have := P553.transportRows_not_retained _ _ _ _ _ _ h
    simp [SlotRowQuery.isRetainedCoordinate] at this

theorem itemRow_mem {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) (i : RetainedItem c b) :
    itemRow c b i ∈ c.rows[b] := by
  rcases i with (i | i) | i
  · exact mem_layout (List.getElem_mem i.isLt)
  · exact right_mem hx b (mem_layout (List.getElem_mem i.isLt))
  · have : (compiledLayout c b).chunks[i] ∈ c.localChunks b :=
      (P1117.mem_chunks b _).mp (List.getElem_mem i.isLt)
    exact (Finset.mem_filter.mp this).2

/-- Position of the row of one retained item. -/
theorem positions {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P m) (b : Fin c.blocks) :
    ∃ J : RetainedItem c b → Fin (c.dim b), ∀ i, c.rows[b][J i] = itemRow c b i := by
  have h : ∀ i, ∃ k : Fin (c.dim b), c.rows[b][k] = itemRow c b i := fun i => by
    obtain ⟨k, hk, he⟩ := List.getElem_of_mem (itemRow_mem hx b i)
    exact ⟨⟨k,hk⟩, he⟩
  choose J hJ using h
  exact ⟨J, hJ⟩

theorem items_independent {c : FiniteChartCode} (hc : c.Separable) (b : Fin c.blocks)
    (J : RetainedItem c b → Fin (c.dim b)) (hJ : ∀ i, c.rows[b][J i] = itemRow c b i)
    (z : RetainedItem c b → ℤ) :
    ∃ v ∈ (compiledProgram c).compile.lattice b, ∀ i, v (J i) = z i := by
  have hm : ∀ i, J i ∈ firstPositions c b := fun i =>
    List.mem_filter.mpr ⟨List.mem_finRange _, by rw [hJ]; exact itemRow_retained c b i⟩
  let k : RetainedItem c b → Fin (firstPositions c b).length := fun i =>
    ⟨(firstPositions c b).idxOf (J i), List.idxOf_lt_length_iff.mpr (hm i)⟩
  have hk : ∀ i, (firstPositions c b)[k i] = J i := fun i => List.getElem_idxOf (k i).isLt
  have hkinj : Function.Injective k := by
    intro i j h
    apply itemRow_injective c b
    rw [← hJ i, ← hJ j, ← hk i, ← hk j, h]
  obtain ⟨y, hy⟩ := hc.2.2.1.1.1 b (Function.extend k z 0)
  refine ⟨(compiledProgram c).compile.M y b, ⟨y, rfl⟩, fun i => ?_⟩
  have := congrFun hy (k i)
  rw [hkinj.extend_apply] at this
  rw [← this, ← hk i]
  rfl

/-- The raw stage fixes the value of each retained item. -/
theorem item_value (c : FiniteChartCode) (b : Fin c.blocks)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    (i : RetainedItem c b) :
    ∃ z, localRetainedRow (compiledLayout c b) a (itemRow c b i).kind = some z := by
  have hf : ∀ {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (i : Fin n), p i →
      ∃ j, (List.finRange n).find? (fun j => decide (p j)) = some j := fun p _ i hi =>
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨i, List.mem_finRange _, by simpa using hi⟩)
  rcases i with (i | i) | i
  · obtain ⟨j, hj⟩ := hf (fun j => (compiledLayout c b).sweeps[j] = (compiledLayout c b).sweeps[i]) i rfl
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨j, hj, rfl⟩⟩
  · obtain ⟨j, hj⟩ := hf (fun j => (compiledLayout c b).sweeps[j] = (compiledLayout c b).sweeps[i]) i rfl
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨j, hj, rfl⟩⟩
  · obtain ⟨j, hj⟩ := hf (fun j => (compiledLayout c b).chunks[j].val =
      (compiledLayout c b).chunks[i].val) i rfl
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨j, hj, rfl⟩⟩

/-- Completion normalizer of one block. -/
theorem completion_total {c : FiniteChartCode} (hc : c.Separable) {x : PalmSample} {P Q : ℝ}
    {m : MosaicMarks} (hx : c.Realized x P m) (hQ : 1 ≤ Q) (b : Fin c.blocks)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length) :
    2 * blockSweeps c b + (compiledLayout c b).chunks.length ≤ blockRank c b ∧
    S13.atomicLaw (S13.fiberMass (localReferenceFiber (compiledProgram c).compile b
      (compiledLayout c b) a) Q 1 0) univ ≤ ENNReal.ofReal (8 * Q) ^
        (blockRank c b - (2 * blockSweeps c b + (compiledLayout c b).chunks.length)) := by
  obtain ⟨J, hJ⟩ := positions hx b
  have h := coset_total_le ((compiledProgram c).compile.lattice b) J (items_independent hc b J hJ)
    hQ (localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a) (by
      rintro o ⟨h1, h2⟩ o' ⟨h1', h2'⟩
      refine ⟨by simpa using Submodule.sub_mem _ h1 h1', fun i => ?_⟩
      obtain ⟨z, hz⟩ := item_value c b a i
      have hk : (compiledProgram c).compile.rowKind b (J i) = (itemRow c b i).kind :=
        congrArg SlotRowQuery.kind (hJ i)
      rw [h2 (J i) z (hk ▸ hz), h2' (J i) z (hk ▸ hz)])
  have hcard : Fintype.card (RetainedItem c b) =
      2 * blockSweeps c b + (compiledLayout c b).chunks.length := by
    simp only [RetainedItem, Fintype.card_sum, Fintype.card_fin]; ring
  rw [hcard] at h
  exact h

end CriticalFK.P1302
