import CriticalFK.H24Defs
import IGBlueprint.Lib.N44_2FinCut

/-! H24, for the proofs of `Gap6` to `Gap8`: a window W inside U falls into finitely many parts, each inside a connected window O i inside U; the O i lie in
different components of U (`split`). And one numbering of the copies for all parts together (`classes_all`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.H24
open P598 (Inside)

/-- A compact part of a connected window lies in a connected window which is inside it. -/
theorem hold {C : Window} (hC : IsPreconnected (C : Set ℂ)) {K : Set ℂ} (hK : IsCompact K) (hKC : K ⊆ (C : Set ℂ)) :
    ∃ O : Window, IsPreconnected (O : Set ℂ) ∧ K ⊆ (O : Set ℂ) ∧ Inside O C := by
  rcases (C : Set ℂ).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · refine ⟨⊥, by simpa using isPreconnected_empty, by rw [h0] at hKC; simpa using hKC, ?_, ?_⟩ <;> simp [points]
  obtain ⟨D, hDC, hD, hDc, hKD, -⟩ := IGBlueprint.Lib.N44_2Fin.exists_hold C.isOpen hC hK hKC hp
  obtain ⟨δ, hδ, hs⟩ := hD.exists_cthickening_subset_open C.isOpen hDC
  have hc : closure (Metric.thickening δ D) ⊆ Metric.cthickening δ D := Metric.closure_thickening_subset_cthickening _ _
  refine ⟨⟨Metric.thickening δ D, Metric.isOpen_thickening⟩, ?_, hKD.trans (Metric.self_subset_thickening hδ D),
    (hD.cthickening).of_isClosed_subset isClosed_closure hc, hc.trans hs⟩
  change IsPreconnected (Metric.thickening δ D)
  have e : Metric.thickening δ D = ⋃ x ∈ D, D ∪ Metric.ball x δ := by
    rw [Metric.thickening_eq_biUnion_ball]
    ext z; simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨x, hx, hz⟩; exact ⟨x, hx, .inr hz⟩
    · rintro ⟨x, hx, hz | hz⟩
      · exact ⟨z, hz, Metric.mem_ball_self hδ⟩
      · exact ⟨x, hx, hz⟩
  rw [e]
  rcases D.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · simp [h0, isPreconnected_empty]
  exact isPreconnected_of_forall x₀ fun y hy => by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨D ∪ Metric.ball x δ, subset_biUnion_of_mem (u := fun x => D ∪ Metric.ball x δ) hx, .inl hx₀, hy,
      hDc.union x hx (Metric.mem_ball_self hδ) (convex_ball x δ).isPreconnected⟩

/-- **W inside U in finitely many parts, one for each component of U which it meets.** -/
theorem split {W U : Window} (h : Inside W U) : ∃ (N : ℕ) (P O : Fin N → Window),
    (W : Set ℂ) = ⋃ i, (P i : Set ℂ) ∧ (∀ i, Inside (P i) (O i)) ∧ (∀ i, Inside (O i) U) ∧ (∀ i, IsPreconnected (O i : Set ℂ)) ∧
    ∀ i j, i ≠ j → Disjoint (closure (O i : Set ℂ)) (closure (O j : Set ℂ)) := by
  obtain ⟨hc, hU⟩ := h
  have hU : closure (W : Set ℂ) ⊆ (U : Set ℂ) := hU
  have hc : IsCompact (closure (W : Set ℂ)) := hc
  let C : ℂ → Set ℂ := connectedComponentIn (U : Set ℂ)
  have oC : ∀ z, IsOpen (C z) := fun z => U.isOpen.connectedComponentIn
  obtain ⟨t, hcov⟩ := hc.elim_nhds_subcover' (fun z _ => C z) fun z hz => (oC z).mem_nhds (mem_connectedComponentIn (hU hz))
  let S : Finset (Set ℂ) := t.image fun z => C z.1
  let e := S.equivFin
  let D : Fin S.card → Set ℂ := fun i => (e.symm i).1
  have hD : ∀ i, ∃ z ∈ (U : Set ℂ), D i = C z := fun i => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (e.symm i).2
    exact ⟨z.1, hU z.2, hz.symm⟩
  have oD : ∀ i, IsOpen (D i) := fun i => by obtain ⟨z, -, h⟩ := hD i; rw [h]; exact oC z
  have pD : ∀ i, IsPreconnected (D i) := fun i => by obtain ⟨z, -, h⟩ := hD i; rw [h]; exact isPreconnected_connectedComponentIn
  have sD : ∀ i, D i ⊆ (U : Set ℂ) := fun i => by obtain ⟨z, -, h⟩ := hD i; rw [h]; exact connectedComponentIn_subset _ _
  have dD : ∀ i j, i ≠ j → Disjoint (D i) (D j) := fun i j hij => by
    refine disjoint_left.2 fun x hx hy => hij ?_
    obtain ⟨z, -, h⟩ := hD i
    obtain ⟨w, -, h'⟩ := hD j
    rw [h] at hx; rw [h'] at hy
    exact e.symm.injective (Subtype.ext (by
      change D i = D j
      rw [h, h']; exact (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm))
  have cD : closure (W : Set ℂ) ⊆ ⋃ i, D i := fun x hx => by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨e ⟨C z.1, Finset.mem_image_of_mem _ hz⟩, by change x ∈ (e.symm (e _)).1; rw [e.symm_apply_apply]; exact hxz⟩
  have kD : ∀ i, closure (W : Set ℂ) ∩ D i = closure (W : Set ℂ) \ ⋃ j ∈ {j | j ≠ i}, D j := fun i => by
    ext x
    constructor
    · rintro ⟨hx, hi⟩
      refine ⟨hx, fun h => ?_⟩
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (dD j i hj) hxj hi
    · rintro ⟨hx, hn⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (cD hx)
      by_cases hji : j = i
      · exact ⟨hx, hji ▸ hj⟩
      · exact absurd (mem_iUnion₂.2 ⟨j, hji, hj⟩) hn
  have hK : ∀ i, IsCompact (closure (W : Set ℂ) ∩ D i) := fun i => by
    rw [kD i]; exact hc.diff (isOpen_biUnion fun j _ => oD j)
  choose O hO hKO hOD using fun i => hold (C := ⟨D i, oD i⟩) (pD i) (hK i) inter_subset_right
  have hP : ∀ i, closure ((W : Set ℂ) ∩ D i) ⊆ closure (W : Set ℂ) ∩ D i := fun i =>
    closure_minimal (inter_subset_inter_left _ subset_closure) (hK i).isClosed
  refine ⟨S.card, fun i => ⟨(W : Set ℂ) ∩ D i, W.isOpen.inter (oD i)⟩, O, ?_, fun i => ⟨?_, ?_⟩, fun i => ⟨(hOD i).1, (hOD i).2.trans (sD i)⟩, hO,
    fun i j hij => (dD i j hij).mono (hOD i).2 (hOD j).2⟩
  · change (W : Set ℂ) = ⋃ i, (W : Set ℂ) ∩ D i
    rw [← inter_iUnion]
    exact (inter_eq_left.2 (subset_closure.trans cD)).symm
  · exact (hK i).of_isClosed_subset isClosed_closure (hP i)
  · exact (hP i).trans (hKO i)

/-- A connected set which lies in W lies in one part. -/
theorem one_part {N : ℕ} {W : Window} {P O : Fin N → Window} (hW : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)) (hP : ∀ i, Inside (P i) (O i))
    (hO : ∀ i j, i ≠ j → Disjoint (closure (O i : Set ℂ)) (closure (O j : Set ℂ))) {A : Set ℂ} (hA : IsPreconnected A) (hne : A.Nonempty)
    (hAW : A ⊆ (W : Set ℂ)) : ∃ i, A ⊆ (P i : Set ℂ) := by
  have sP : ∀ i, (P i : Set ℂ) ⊆ closure (O i : Set ℂ) := fun i => (subset_closure.trans (hP i).2).trans subset_closure
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hW ▸ hAW hx)
  refine ⟨i, fun y hy => ?_⟩
  by_contra hn
  have hu : A ⊆ (P i : Set ℂ) ∪ ⋃ j ∈ {j | j ≠ i}, (P j : Set ℂ) := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hW ▸ hAW hz)
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_iUnion₂.2 ⟨j, hji, hj⟩)
  obtain ⟨z, -, hz, hz'⟩ := hA _ _ (P i).isOpen (isOpen_biUnion fun j _ => (P j).isOpen) hu ⟨x, hx, hi⟩ ⟨y, hy, (hu hy).resolve_left hn⟩
  obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 hz'
  exact disjoint_left.1 (hO j i hj) (sP j hz') (sP i hz)

/-- Finitely many divisions of the copies into finitely many classes have a common one. -/
theorem classes_all {N : ℕ} {R : Fin N → ℕ → ℕ → Prop} (h : ∀ i, ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → R i s t) :
    ∃ (m : ℕ) (c : ℕ → Fin m), ∀ s t, c s = c t → ∀ i, R i s t := by
  choose m c hc using h
  let e := Fintype.equivFin ((i : Fin N) → Fin (m i))
  exact ⟨_, fun s => e fun i => c i s, fun s t h i => hc i s t (congrFun (e.injective h) i)⟩

end CriticalFK.H24
#print axioms CriticalFK.H24.split
#print axioms CriticalFK.H24.one_part
