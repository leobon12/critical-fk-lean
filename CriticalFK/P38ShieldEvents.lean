import CriticalFK.P38ShieldApproximation

/-! The two consequences of a separating cell needed for the local laws:
all large loops lie in its outer window, and its own boundary is retained. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem annularCell_large_trace_subset {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1)))
    {Γ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ)
    {r N δ : ℝ} (hδ : 0 ≤ δ)
    (hr : ∀ x : Sphere, x ∉ S43.disk r → dist x OnePoint.infty < δ / 2)
    (ha : AnnularCell U c k 0 r N)
    {a : NonconstantLoop} (hz : Γ.multiplicity a ≠ 0) (hlarge : δ < a.val.diameter) :
    a.val.trace ⊆ S43.disk N := by
  obtain ⟨t, _, ht, hi, ho⟩ := ha
  let T := nestingDomainTree U c k hc hs
  obtain ⟨⟨e, he⟩, _⟩ := s43_readout_iff.1 hΓ
  by_contra hn
  let i : Occurrence Γ := ⟨(a, 0), Nat.pos_of_ne_zero hz⟩
  let s := e.symm i
  have htr : a.val.trace = frontier (T.domain s.val) := by
    have hh := he s
    rw [show e s = i from e.apply_symm_apply i] at hh
    exact hh
  have hdis : Disjoint a.val.trace (S43.disk r) := by
    apply disjoint_left.2
    intro x hx hxr
    have hxt : x ∈ T.domain t :=
      (image_mono (Metric.ball_subset_closedBall.trans hi)) hxr
    obtain ⟨v, hv, hev⟩ := T.frontier_hits_domain s.val t s.property.2 ht
      ⟨x, htr ▸ hx, hxt⟩
    apply hn
    rw [htr, hev]
    exact (frontier_subset_closure.trans (T.closure_proper_suffix hv t
      (hev ▸ s.property.2))).trans (image_mono ho)
  exact (not_le_of_gt hlarge) (loop_diameter_le_of_outside hδ hr hdis)

theorem annularCell_localCollection_ne_empty {U : Window} {c : ℝ} {k : Fld U}
    {Γ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ)
    {r N M : ℝ} (hNM : N < M) (ha : AnnularCell U c k 0 r N) :
    localCollection (S43.disk M) Γ ≠ emptyCollection := by
  obtain ⟨s, hs, ha, _, ho⟩ := ha
  obtain ⟨⟨e, he⟩, _⟩ := s43_readout_iff.1 hΓ
  let i := e ⟨s, hs, ha⟩
  have htr := he ⟨s, hs, ha⟩
  have hc : closure (onSphere (nodeState U c k s).1) ⊆
      OnePoint.some '' Metric.closedBall (0 : ℂ) N :=
    closure_minimal (image_mono (ho.trans Metric.ball_subset_closedBall))
      ((isCompact_closedBall (0 : ℂ) N).image OnePoint.continuous_coe).isClosed
  have hi : (occurrenceLoop i).trace ⊆ S43.disk M :=
    htr ▸ (frontier_subset_closure.trans hc).trans
      (image_mono (Metric.closedBall_subset_ball hNM))
  intro hh
  have hm := congrArg (fun C : LoopCollection => C.multiplicity i.val.1) hh
  change (if (occurrenceLoop i).trace ⊆ S43.disk M then Γ.multiplicity i.val.1 else 0) = 0 at hm
  rw [if_pos hi] at hm
  exact Nat.not_lt_zero _ (hm ▸ i.property)

theorem filterCollection_eq_empty_iff (A : Set Loop) (Γ : LoopCollection) :
    filterCollection A Γ = emptyCollection ↔
      ∀ a : NonconstantLoop, a.val ∈ A → Γ.multiplicity a = 0 := by
  constructor
  · intro hh a ha
    have hm := congrArg (fun C : LoopCollection => C.multiplicity a) hh
    simpa only [filterCollection_multiplicity, if_pos ha, emptyCollection] using hm
  · intro hh
    apply collection_ext
    intro a
    change (if a.val ∈ A then Γ.multiplicity a else 0) = 0
    split_ifs with ha
    · exact hh a ha
    · rfl

theorem measurableSet_exists_loop {A : Set Loop} (hA : MeasurableSet A) :
    MeasurableSet {Γ : LoopCollection |
      ∃ a : NonconstantLoop, Γ.multiplicity a ≠ 0 ∧ a.val ∈ A} := by
  letI := collection_secondCountable
  have he : {Γ : LoopCollection | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ a.val ∈ A} =
      {Γ | filterCollection A Γ ≠ emptyCollection} := by
    ext Γ
    simp only [mem_setOf_eq, ne_eq, filterCollection_eq_empty_iff, not_forall]
    tauto
  rw [he]
  exact (measurableSet_eq_fun (measurable_filterCollection hA) measurable_const).compl

theorem measurableSet_large_outside (δ M : ℝ) :
    MeasurableSet {Γ : LoopCollection | ∃ a : NonconstantLoop,
      Γ.multiplicity a ≠ 0 ∧ δ < a.val.diameter ∧ ¬ a.val.trace ⊆ S43.disk M} :=
  measurableSet_exists_loop ((measurableSet_lt measurable_const
    P13.diameter_continuous.measurable).inter
      (measurableSet_trace_subset_open (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).compl)

#print axioms annularCell_large_trace_subset
#print axioms annularCell_localCollection_ne_empty
#print axioms measurableSet_large_outside

end CriticalFK.P38
