import CriticalFK.P38Defs
import CriticalFK.P38JordanBoundary

/-! Deterministic assembly for the actual list-indexed two-valued-set
iteration. The inputs naming Jordan geometry, local finiteness, and boundary
disjointness are not supplied by these lemmas. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem cell_subset (U : Window) (A : S10.Layer) (n : ℕ) :
    points (S10.cell U A n) ⊆ points U := by
  unfold S10.cell points win
  by_cases hn : S10.CellIndex U A n
  · simp only [if_pos hn]
    exact interior_subset.trans ((connectedComponentIn_subset _ _).trans diff_subset)
  · simp only [if_neg hn, interior_empty]
    exact empty_subset _

theorem node_domain_subset_parent (U : Window) (c : ℝ) (h : Fld U)
    (s : List ℕ) (n : ℕ) :
    points (nodeState U c h (n :: s)).1 ⊆ points (nodeState U c h s).1 :=
  cell_subset _ _ _

theorem node_domain_subset_root (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    points (nodeState U c h s).1 ⊆ points U := by
  induction s with
  | nil => exact Subset.rfl
  | cons n s ih => exact (node_domain_subset_parent U c h s n).trans ih

theorem node_domain_bounded {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (h : Fld U) (s : List ℕ) :
    Bornology.IsBounded (points (nodeState U c h s).1) :=
  hU.subset (node_domain_subset_root U c h s)

theorem node_boundedDisk {U : Window} (hU : Bornology.IsBounded (points U))
    (c : ℝ) (h : Fld U) (s : List ℕ)
    (hs : JordanDisk (onSphere (nodeState U c h s).1)) :
    P25.BoundedDisk (nodeState U c h s).1 := by
  obtain ⟨f, hf, _⟩ := hs
  exact ⟨⟨f, hf.1⟩, node_domain_bounded hU c h s⟩

/-- Cell diameter is an ancestor-monotone weight. Boundary diameter alone
is not asserted to be ancestor-monotone in the spherical metric. -/
def nodeWeight (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : ℝ :=
  Metric.diam (onSphere (nodeState U c h s).1)

theorem nodeWeight_parent (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) (n : ℕ) :
    nodeWeight U c h (n :: s) ≤ nodeWeight U c h s :=
  Metric.diam_mono (image_mono (node_domain_subset_parent U c h s n))
    (isCompact_univ.isBounded.subset (subset_univ _))

theorem boundary_diameter_le_nodeWeight (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) :
    Metric.diam (frontier (onSphere (nodeState U c h s).1)) ≤ nodeWeight U c h s := by
  have hd := Metric.diam_mono
    (frontier_subset_closure : frontier (onSphere (nodeState U c h s).1) ⊆ _)
    (isCompact_univ.isBounded.subset (subset_univ _))
  simpa only [Metric.diam, Metric.ediam_closure, nodeWeight] using hd

abbrev ActiveIndex (U : Window) (c : ℝ) (h : Fld U) :=
  {s : List ℕ // s ≠ [] ∧ ActiveNode U c h s}

theorem nested_readout_unique {U : Window} {c : ℝ} {h : Fld U}
    {Γ Δ : LoopCollection} (hΓ : IsNestedReadout U c h Γ)
    (hΔ : IsNestedReadout U c h Δ)
    (hsΓ : ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple)
    (hsΔ : ∀ i : Occurrence Δ, (occurrenceLoop i).IsSimple) : Γ = Δ := by
  obtain ⟨e, he⟩ := hΓ
  obtain ⟨f, hf⟩ := hΔ
  apply collection_eq_of_occurrence_equiv (e.symm.trans f)
  intro i
  apply simple_loop_eq_of_trace (hsΔ _) (hsΓ _)
  change (occurrenceLoop (f (e.symm i))).trace = (occurrenceLoop i).trace
  rw [hf, ← he, e.apply_symm_apply]

theorem nested_readout_exists_unique (U : Window) (c : ℝ) (h : Fld U)
    (hj : ∀ s : ActiveIndex U c h, JordanDisk (onSphere (nodeState U c h s).1))
    (hf : ∀ ε > 0, {s : ActiveIndex U c h |
      ε < Metric.diam (frontier (onSphere (nodeState U c h s).1))}.Finite)
    (hd : Pairwise (fun s t : ActiveIndex U c h =>
      Disjoint (frontier (onSphere (nodeState U c h s).1))
        (frontier (onSphere (nodeState U c h t).1)))) :
    ∃! Γ : LoopCollection, IsNestedReadout U c h Γ ∧ Γ.IsSimpleDisjoint := by
  let l (s : ActiveIndex U c h) := jordanBoundary (onSphere (nodeState U c h s).1) (hj s)
  have hl : LocallyFiniteLoops l := by
    intro ε hε
    simpa only [l, jordanBoundary_diameter] using hf ε hε
  have hs : ∀ s, (l s).val.IsSimple := fun s => (jordanBoundary_spec _ (hj s)).1
  have ht (s : ActiveIndex U c h) :
      (l s).val.trace = frontier (onSphere (nodeState U c h s).1) :=
    (jordanBoundary_spec _ (hj s)).2
  have hdisj : Pairwise (fun s t => Disjoint (l s).val.trace (l t).val.trace) := by
    intro s t hst
    rw [ht, ht]
    exact hd hst
  refine ⟨indexedCollection l hl, ⟨?_, indexedCollection_simple_disjoint l hl hs hdisj⟩, ?_⟩
  · exact ⟨indexedOccurrenceEquiv l hl, ht⟩
  · intro Γ hΓ
    apply nested_readout_unique hΓ.1 _ hΓ.2.1
      (indexedCollection_simple_disjoint l hl hs hdisj).1
    exact ⟨indexedOccurrenceEquiv l hl, ht⟩

#print axioms node_boundedDisk
#print axioms boundary_diameter_le_nodeWeight
#print axioms nested_readout_unique
#print axioms nested_readout_exists_unique

end CriticalFK.P38
