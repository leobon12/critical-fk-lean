import CriticalFK.P38TreeRestriction
import CriticalFK.P38FilteredOccurrences
import CriticalFK.P38SubtreeReadout
import CriticalFK.P38DiskLaw

/-! Restriction to the open interior of an active cell is exactly the fresh
nested readout in that cell. Parent and sibling loops are excluded by
geometric separation; all descendant copies are retained. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

def nestingDomainTree (U : Window) (c : ℝ) (k : Fld U)
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1))) :
    SeparatedDomainTree Sphere where
  domain s := onSphere (nodeState U c k s).1
  active := ActiveNode U c k
  isOpen _ := sphereWindow_isOpen _
  parent_active _ _ h := h.1
  child_closure i s := hc s i
  siblings s i j hi hj hij := disjoint_closures_of_frontiers
    (sphereWindow_isOpen _) (sphereWindow_isOpen _)
    (node_siblings_disjoint U c k s hij) (hs s i j hi hj hij)

theorem s43_readout_restrict_cell {U : Window} {c : ℝ} {k : Fld U}
    (hc : ChildClosureInside U c k)
    (hs : ∀ s i j, ActiveNode U c k (i :: s) → ActiveNode U c k (j :: s) → i ≠ j →
      Disjoint (frontier (onSphere (nodeState U c k (i :: s)).1))
        (frontier (onSphere (nodeState U c k (j :: s)).1)))
    {Γ : LoopCollection} (hΓ : S43.IsNestedReadout U c k Γ)
    (t : List ℕ) (ht : ActiveNode U c k t) :
    S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
      (restrictField (nodeState U c k t).1 k)
      (localCollection (onSphere (nodeState U c k t).1) Γ) := by
  let T := nestingDomainTree U c k hc hs
  obtain ⟨⟨e, he⟩, hsimple⟩ := s43_readout_iff.1 hΓ
  let V := (nodeState U c k t).1
  let d := (nodeState U c k t).2
  let kV := restrictField V k
  let A := ActiveIndex V d kV
  let B := {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ onSphere V}
  let app (s : A) : ActiveIndex U c k :=
    ⟨s.val ++ t, by
      refine ⟨fun hn => s.property.1 ((List.append_eq_nil_iff.1 hn).1), ?_⟩
      exact (activeNode_append U c k s.val t).2 ⟨ht, s.property.2⟩⟩
  let F : A → B := fun s => ⟨e (app s), by
    rw [he]
    exact frontier_subset_closure.trans
      (T.closure_proper_suffix s.property.1 t (app s).property.2)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro s s' hh
      apply Subtype.ext
      have h₁ := congrArg Subtype.val (e.injective (congrArg Subtype.val hh))
      exact List.append_cancel_right h₁
    · intro i
      let v := e.symm i.val
      have hin : frontier (T.domain v.val) ⊆ T.domain t := by
        change frontier (onSphere (nodeState U c k v.val).1) ⊆ onSphere V
        rw [← he v]
        simpa only [v, e.apply_symm_apply] using i.property
      have hn : (frontier (T.domain v.val)).Nonempty := by
        change (frontier (onSphere (nodeState U c k v.val).1)).Nonempty
        rw [← he v]
        exact range_nonempty _
      obtain ⟨s, hsn, hse⟩ := (T.frontier_subset_domain_iff v.val t v.property.2 ht hn).1 hin
      have hsa : ActiveNode V d kV s :=
        ((activeNode_append U c k s t).1 (hse ▸ v.property.2)).2
      refine ⟨⟨s, hsn, hsa⟩, ?_⟩
      apply Subtype.ext
      change e (app ⟨s, hsn, hsa⟩) = i.val
      rw [← e.apply_symm_apply i.val]
      apply congrArg e
      apply Subtype.ext
      exact hse.symm
  let f := Equiv.ofBijective F hF
  let g := filterOccurrenceEquiv {a : Loop | a.trace ⊆ onSphere V} Γ
  apply s43_readout_iff.2
  refine ⟨⟨f.trans g, ?_⟩, ?_⟩
  · intro s
    change (occurrenceLoop (e (app s))).trace = frontier (onSphere (nodeState V d kV s).1)
    rw [he]
    exact congrArg (fun p : Window × ℝ => frontier (onSphere p.1))
      (nodeState_append U c k s.val t)
  · intro i
    change Occurrence (filterCollection {a : Loop | a.trace ⊆ onSphere V} Γ) at i
    have hloop := filterOccurrenceEquiv_loop {a : Loop | a.trace ⊆ onSphere V} Γ (g.symm i)
    change occurrenceLoop (g (g.symm i)) = occurrenceLoop (g.symm i).val at hloop
    have hloop' : occurrenceLoop i = occurrenceLoop (g.symm i).val := by
      simpa only [g.apply_symm_apply] using hloop
    exact hloop'.symm ▸ hsimple (g.symm i).val

theorem s43_ae_restrict_cell_readout (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ t : List ℕ, ActiveNode U c k t →
      S43.IsNestedReadout (nodeState U c k t).1 (nodeState U c k t).2
        (restrictField (nodeState U c k t).1 k)
        (localCollection (onSphere (nodeState U c k t).1) (nestingCollectionReader U c k)) := by
  filter_upwards [ae_childClosureInside h.1 hU c,
    s43_ae_sibling_boundaries h hU c,
    s43_ae_nestingCollectionReader h hU c] with k hc hs hr t ht
  exact s43_readout_restrict_cell hc
    (fun s i j hi hj hij => (hs s hi.1).2 i j hi hj hij) hr.1 t ht

#print axioms s43_readout_restrict_cell
#print axioms s43_ae_restrict_cell_readout

end CriticalFK.P38
