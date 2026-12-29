import CriticalFK.P1755Scale
import CriticalFK.P1402Plan
import CriticalFK.P1302Places
import CriticalFK.P1755Free
import CriticalFK.P1926

/-! P1755. **`P1402.Gap5`: unbalanced maps are rare**, and so are charts with a gap and charts which are not linked
(`P1755Free.loose_rare`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1755
open I01 P1299 P1402

/-- The events of a piece are events of its caller. -/
theorem piece_event {x : PalmSample} {P : ℝ} {all : MosaicRequests} {m : MosaicMarks} {i : ℕ} (q : MosaicRequest)
    {e} (he : e ∈ (readMosaicPiece x P all m i q).events) : e ∈ mosaicTrace x q.address := by
  have jump : ∀ {a ε face rank j} {e' : PeelEvent (ST1.representative x.2.1.1.1)},
      mosaicJump x a P ε face rank = some (j, e') → e' ∈ mosaicTrace x a := by
    intro a ε face rank j e' h
    simp only [mosaicJump, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨i, -, e2, h2, h3⟩ := h
    simp only [Option.some.injEq, Prod.mk.injEq] at h3
    exact h3.2 ▸ List.mem_of_getElem? h2
  cases q with
  | fresh a => simp [readMosaicPiece] at he
  | sweep a t u => exact List.mem_of_mem_drop (List.mem_of_mem_take he)
  | terminal a t => simp [readMosaicPiece] at he
  | central t u => simp [readMosaicPiece] at he
  | bridge a ε | face a ε | chunk a ε t u =>
    simp only [readMosaicPiece] at he
    split at he
    · simp at he
    · rename_i h
      have he' := List.mem_singleton.1 he
      subst he'
      exact jump h

/-- Realized charts with an unbalanced ring are rare, for every chart, separable or not; no limit law is used. -/
theorem unbalanced_rare (c : FiniteChartCode) (bound : ℕ) :
    Tendsto (fun P : ℝ => ((pairLaw P).prod mosaicMarkLaw) {z | z ∈ chartEvent c bound P ∧ ¬ P1300.SidesBalanced c P z.1 z.2}) atTop (𝓝 0) := by
  have := marks_sfinite
  let L := ((mosaicRequests c.key.requests).map MosaicRequest.address).toFinset
  let M := mosaicMarkLaw {m | boundedChartMarks c bound m}
  have hM : M ≠ ∞ := (P1300.bounded_finite c bound).ne
  let E : ℝ → S12.Address → Set PalmSample := fun P a =>
    {x | ∃ e ∈ mosaicTrace x a, ∃ s r, e.step = F14.Step.face s r ∧ Off (P ^ (3 / 4 : ℝ)) r}
  have hlim : Tendsto (fun P : ℝ => ∑ a ∈ L, pairLaw P (E P a) * M) atTop (𝓝 0) := by
    have := tendsto_finsetSum L fun a _ => ENNReal.Tendsto.mul_const (b := M) (address_small a) (Or.inr hM)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) fun P => ?_
  have hsub : {z | z ∈ chartEvent c bound P ∧ ¬ P1300.SidesBalanced c P z.1 z.2} ⊆ ⋃ a ∈ L, E P a ×ˢ {m | boundedChartMarks c bound m} := by
    rintro ⟨x, m⟩ ⟨h1, h2⟩
    unfold P1300.SidesBalanced at h2
    push Not at h2
    obtain ⟨p, hp, e, he, s, r, hs, hr⟩ := h2
    obtain ⟨i, hi, hread⟩ := P1302.piece_read hp
    rw [hread] at he
    exact mem_iUnion₂.2 ⟨p.request.address, List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_of_getElem? hi)),
      ⟨e, piece_event _ he, s, r, hs, hr⟩, h1.1⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  exact (Measure.prod_prod _ _).le

/-- **`P1402.Gap5`**, for the good event with `Closed`, `Tight` and the red root (reader H22): the three new clauses are `P1926.open_rare` and `redless_rare`. -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1402.Gap5 := fun c _ bound P hP1 hP => by
  have h0 : ∀ j, 0 < P j := fun j => zero_lt_one.trans (hP1 j)
  have h2 := (((unbalanced_rare c bound).comp hP).add (loose_rare h1 h3 c bound P h0 hP)).add
    ((P1926.open_rare h1 h3 c bound P h0 hP).add (P1926.redless_rare h1 h3 c bound P h0 hP))
  rw [add_zero, add_zero] at h2
  have h4 : Tendsto (fun j => badLaw c bound (P j) univ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun j => ?_
    unfold badLaw
    rw [Measure.map_apply (key_measurable c) .univ, preimage_univ, Measure.restrict_apply_univ]
    refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    rintro z ⟨h1, h2⟩
    by_cases h5 : P1300.SidesBalanced c (P j) z.1 z.2
    · by_cases h6 : P1300.Linked (mosaicRequests c.key.requests) ∧ P1300.NoGap (finiteMosaicPieces z.1 (P j) c.key.requests z.2)
      · by_cases h8 : [0] ∈ P1302.callers c
        · exact .inr (.inl ⟨h1.1, h1.2, fun h7 => h2 ⟨h5, h6.1, h6.2, h7.1, h7.2, h8⟩⟩)
        · exact .inr (.inr ⟨h1.1, h1.2, h8⟩)
      · exact .inl (.inr ⟨h1.1, h1.2, h6⟩)
    · exact .inl (.inl ⟨h1, h5⟩)
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  rwa [ENNReal.toReal_zero] at h

end CriticalFK.P1755
#print axioms CriticalFK.P1755.Gap5_of
