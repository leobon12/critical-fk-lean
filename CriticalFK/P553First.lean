import CriticalFK.I01TopProjections
import CriticalFK.P552Cases

/-! The retained rows are distinct coordinate projections over the integers. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical
namespace CriticalFK.P553

def retainedKey : I01.SlotRowQuery → S12.CoordinateKey
  | .outer j => .outer j
  | .left j => .sweepLeft j
  | .right j => .sweepRight j
  | _ => .bridge 0

theorem retainedKey_injective {q q' : I01.SlotRowQuery}
    (hq : q.isRetainedCoordinate = true) (hq' : q'.isRetainedCoordinate = true)
    (h : retainedKey q = retainedKey q') : q = q' := by
  cases q <;> cases q' <;> simp_all [I01.SlotRowQuery.isRetainedCoordinate, retainedKey]

theorem retainedKey_not_fresh (q : I01.SlotRowQuery)
    (hq : q.isRetainedCoordinate = true) :
    (match retainedKey q with | .freshMark _ _ => false | _ => true) = true := by
  cases q <;> simp_all [I01.SlotRowQuery.isRetainedCoordinate, retainedKey]

theorem pieceRows_key_mem (h i : ℕ) (q : I01.SlotRowQuery)
    (hq : q ∈ I01.pieceRows h i) (hr : q.isRetainedCoordinate = true) :
    retainedKey q ∈ (I01.mosaicSchema (I01.mosaicRequests h)).first := by
  unfold I01.pieceRows at hq
  split at hq
  · rename_i a ha
    have hm : (a, i) ∈ (I01.mosaicRequests h).zipIdx := by
      exact List.mem_zipIdx_iff_getElem?.mpr ha
    apply List.mem_flatMap.mpr
    refine ⟨(a,i), hm, ?_⟩
    cases a <;> cases q <;>
      simp_all [I01.MosaicRequest.isChunk, I01.MosaicRequest.isSweep,
        I01.requestCoordinates, I01.SlotRowQuery.isRetainedCoordinate, retainedKey]
  · simp at hq

theorem transportRows_not_retained (x : I01.PalmSample) (P : ℝ) (h : ℕ)
    (m : I01.MosaicMarks) (g : List ℕ) (q : I01.SlotRowQuery)
    (hq : q ∈ I01.transportRows x P h m g) : q.isRetainedCoordinate = false := by
  obtain ⟨a, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b, _, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨r, _, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> rfl

theorem retained_key_mem (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (q : I01.SlotRowQuery) (hq : q ∈ c.rows[b])
    (hr : q.isRetainedCoordinate = true) : retainedKey q ∈ c.key.schema.first := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he : c.rows[b] =
      ((c.groups[b.val]).flatMap (I01.pieceRows c.key.requests) ++
        I01.transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hs
  rw [he, List.mem_dedup, List.mem_append] at hq
  have hk : retainedKey q ∈ (I01.mosaicSchema (I01.mosaicRequests c.key.requests)).first := by
    rcases hq with hq | hq
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
      exact pieceRows_key_mem _ _ _ hi hr
    · have := transportRows_not_retained _ _ _ _ _ _ hq
      simp_all
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨hk, retainedKey_not_fresh q hr⟩)

theorem retained_value (k : I01.SlotChartKey) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (q : I01.SlotRowQuery) (hr : q.isRetainedCoordinate = true)
    (i : Fin k.schema.first.length) (hi : k.schema.first[i] = retainedKey q) :
    (I01.slotRowValue k x P m q).getD 0 = (I01.chartCoordinates k x P m).Y i := by
  cases q <;> simp only [I01.SlotRowQuery.isRetainedCoordinate, Bool.false_eq_true] at hr
  all_goals simp only [I01.chartCoordinates, hi, retainedKey, I01.slotRowValue, I01.mosaicFirstValue]

theorem retained_compiled (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (j : Fin (c.dim b)) (hr : c.rows[b][j].isRetainedCoordinate = true)
    (i : Fin c.key.schema.first.length) (hi : c.key.schema.first[i] = retainedKey c.rows[b][j]) :
    (I01.compiledRow c c.rows[b][j]).compile = (S12.SlotExpression.first i).compile := by
  apply I01.compiledRow_unique c hc
  intro x P m hx
  obtain ⟨e, he⟩ := hc.2 b j
  have hv := he x P m hx
  have hk := retained_value c.key x P m c.rows[b][j] hr i hi
  rw [hv] at hk
  simpa only [Option.getD_some, S12.SlotExpression.eval] using hv.trans (congrArg some hk)

theorem rows_nodup (c : I01.FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks) :
    c.rows[b].Nodup := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc
  have hs := P552.realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hs, List.length_map] using hb
  have he := congrArg (fun rows => rows[b.val]?) hs
  simp only [List.getElem?_eq_getElem b.isLt, List.getElem?_map,
    List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] at he
  rw [show c.rows[b] = _ from he]
  exact List.nodup_dedup _

def retainedPosition (c : I01.FiniteChartCode) (b : Fin c.blocks)
    (j : Fin (I01.firstPositions c b).length) : Fin (c.dim b) := (I01.firstPositions c b)[j]

theorem retainedPosition_retained (c : I01.FiniteChartCode) (b : Fin c.blocks)
    (j : Fin (I01.firstPositions c b).length) :
    c.rows[b][retainedPosition c b j].isRetainedCoordinate = true :=
  (List.mem_filter.mp (List.getElem_mem j.isLt)).2

def retainedCoordinate (c : I01.FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (j : Fin (I01.firstPositions c b).length) : Fin c.key.schema.first.length :=
  ⟨c.key.schema.first.idxOf (retainedKey c.rows[b][retainedPosition c b j]),
    List.idxOf_lt_length_iff.mpr (retained_key_mem c hc b _
      (List.getElem_mem (retainedPosition c b j).isLt) (retainedPosition_retained c b j))⟩

theorem retainedCoordinate_key (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (j : Fin (I01.firstPositions c b).length) :
    c.key.schema.first[retainedCoordinate c hc b j] =
      retainedKey c.rows[b][retainedPosition c b j] :=
  List.getElem_idxOf (retainedCoordinate c hc b j).isLt

theorem retainedCoordinate_injective (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) : Function.Injective (retainedCoordinate c hc b) := by
  intro i j hij
  have hk : retainedKey c.rows[b][retainedPosition c b i] =
      retainedKey c.rows[b][retainedPosition c b j] := by
    exact (retainedCoordinate_key c hc b i).symm.trans
      ((congrArg c.key.schema.first.get hij).trans (retainedCoordinate_key c hc b j))
  have hq := retainedKey_injective (retainedPosition_retained c b i)
    (retainedPosition_retained c b j) hk
  have hp : retainedPosition c b i = retainedPosition c b j :=
    List.nodup_iff_injective_getElem.mp (rows_nodup c hc b) hq
  exact List.nodup_iff_injective_getElem.mp
    ((List.nodup_finRange (c.dim b)).filter _) hp

theorem retained_surjective (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (z : IntVec (I01.firstPositions c b).length) :
    ∃ y : IntVec c.key.schema.first.length,
      (LinearMap.funLeft ℤ ℤ (fun i => (I01.firstPositions c b)[i]))
        ((I01.compiledProgram c).compile.M y b) = z := by
  refine ⟨Function.extend (retainedCoordinate c hc b) z 0, ?_⟩
  funext i
  change (I01.compiledRow c c.rows[b][retainedPosition c b i]).compile.first _ = z i
  rw [retained_compiled c hc b _ (retainedPosition_retained c b i) _
    (retainedCoordinate_key c hc b i)]
  exact (retainedCoordinate_injective c hc b).extend_apply z 0 i

theorem U7_11a_first_of : I01.U7_11a_first := by
  intro Ω _ p B buffers A _ _ h
  by_cases hc : (I01.chartIndex h).1.Compilable
  · exact .of_forall fun _ b z => retained_surjective _ hc b z
  · simp [I01.chartProjections, I01.compiledChartLaw, hc]

#print axioms U7_11a_first_of

end CriticalFK.P553
