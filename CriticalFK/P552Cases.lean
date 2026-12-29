import CriticalFK.I01DefsLocalCases

/-! Finite row bookkeeping for P552. These facts do not assert containment
of physical interfaces; the strict raw-prefix interpreter remains separate. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P552

theorem compilable_realized (c : I01.FiniteChartCode) (hc : c.Compilable) :
    ∃ x P m, c.Realized x P m := by
  by_contra hn
  have he := hc.1 (.unit 0) (.unit 1) (by
    intro x P m hx
    exact False.elim (hn ⟨x, P, m, hx⟩))
  have := congrArg S12.IntegerRow.constant he
  norm_num [S12.SlotExpression.compile] at this

theorem pieceRows_not_transport (h i : ℕ) (s t : I01.BoundaryPort)
    (rev : Bool) (k : ℕ) :
    I01.SlotRowQuery.transport s t rev k ∉ I01.pieceRows h i := by
  unfold I01.pieceRows
  split
  · simp only [List.mem_append]
    split <;> split <;> split <;> simp_all
  · simp

theorem transportRows_paired (x : I01.PalmSample) (P : ℝ) (h : ℕ)
    (m : I01.MosaicMarks) (g : List ℕ) (s t : I01.BoundaryPort)
    (rev : Bool) (k : ℕ)
    (hq : I01.SlotRowQuery.transport s t rev k ∈ I01.transportRows x P h m g) :
    I01.SlotRowQuery.threshold s t rev k ∈ I01.transportRows x P h m g := by
  obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨b, hb, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨j, hj, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq
  · cases hq
    exact List.mem_flatMap.mpr ⟨s, ha, List.mem_flatMap.mpr ⟨t, hb,
      List.mem_flatMap.mpr ⟨k, hj, by simp⟩⟩⟩
  · contradiction

theorem realized_rows (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (hx : c.Realized x P m) :
    c.rows = c.groups.map fun g =>
      (g.flatMap (I01.pieceRows c.key.requests) ++
        I01.transportRows x P c.key.requests m g).dedup := by
  conv_lhs => rw [← hx.2]
  rfl

theorem realized_threshold_mem (c : I01.FiniteChartCode) (x : I01.PalmSample) (P : ℝ)
    (m : I01.MosaicMarks) (hx : c.Realized x P m) (b : Fin c.blocks)
    (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ)
    (hq : I01.SlotRowQuery.transport s t rev k ∈ c.rows[b]) :
    I01.SlotRowQuery.threshold s t rev k ∈ c.rows[b] := by
  have hr := realized_rows c x P m hx
  have hb : b.val < c.groups.length := by
    have hb := b.isLt
    change b.val < c.rows.length at hb
    simpa only [hr, List.length_map] using hb
  have he : c.rows[b] =
      ((c.groups[b.val]).flatMap (I01.pieceRows c.key.requests) ++
        I01.transportRows x P c.key.requests m (c.groups[b.val])).dedup := by
    simpa only [Fin.getElem_fin, List.getElem?_eq_getElem b.isLt, List.getElem?_map,
      List.getElem?_eq_getElem hb, Option.map_some, Option.some.injEq] using
      congrArg (fun rows => rows[b.val]?) hr
  rw [he, List.mem_dedup, List.mem_append] at hq ⊢
  rcases hq with hq | hq
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    exact False.elim (pieceRows_not_transport _ _ _ _ _ _ hi)
  · exact Or.inr (transportRows_paired _ _ _ _ _ _ _ _ _ hq)

/-- Every listed transport has its threshold companion, without any
asymptotic or spatial hypothesis. -/
theorem viableCases_kept {Ω : Type} [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
    (c : I01.FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (z : Ω × I01.MosaicMarks) :
    ∀ v ∈ I01.viableCases p c b z, v.kept = true := by
  obtain ⟨x, P, m, hx⟩ := compilable_realized c hc
  intro v hv
  obtain ⟨q, hq, hv⟩ := List.mem_filterMap.mp hv
  cases q <;> simp only at hv
  all_goals try contradiction
  case transport s t rev k =>
    simp only [Option.some.injEq] at hv
    subst v
    exact decide_eq_true (realized_threshold_mem c x P m hx b s t rev k hq)

/-- Threshold and transport semantics share the translation integer.
The running minimum remains in the raw sweep; see I01-GAPS section 39. -/
theorem thresholdRow_eq_transportRow (c : I01.FiniteChartCode)
    (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ) :
    I01.compiledRow c (.threshold s t rev k) =
      I01.compiledRow c (.transport s t rev k) := rfl

#print axioms compilable_realized
#print axioms viableCases_kept
#print axioms thresholdRow_eq_transportRow

end CriticalFK.P552
