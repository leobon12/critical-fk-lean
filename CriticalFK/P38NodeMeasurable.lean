import CriticalFK.P38NestedReadout
import CriticalFK.P202CarpetMeas

/-! Measurability and the exact restart identity for the list-indexed
iteration. The jointly measurable two-valued family is an explicit input;
separate choices on deterministic domains do not suffice. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38

theorem measurable_nodeLayer_of_state
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (s : List ℕ)
    (hs : Measurable (fun p : ℝ × Fld U => nodeState U p.1 p.2 s)) :
    Measurable (fun p : ℝ × Fld U => nodeLayer U p.1 p.2 s) := by
  have hm : Measurable (fun p : ℝ × Fld U =>
      ((nodeState U p.1 p.2 s).1, (nodeState U p.1 p.2 s).2, p.2)) :=
    hs.fst.prodMk (hs.snd.prodMk measurable_snd)
  convert (P202.measurable_firstLayer hF U).comp hm using 1
  funext p
  exact (P202.firstLayer_of_le
    (U := U) (p := ((nodeState U p.1 p.2 s).1, (nodeState U p.1 p.2 s).2, p.2))
    (node_domain_subset_root U p.1 p.2 s)).symm

theorem measurable_nodeState (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => nodeState U p.1 p.2 s) := by
  induction s with
  | nil => exact measurable_const.prodMk measurable_fst
  | cons n s ih =>
    have hL := measurable_nodeLayer_of_state hF U s ih
    exact ((P202.measurable_cell n).comp (ih.fst.prodMk hL)).prodMk
      ((P202.measurable_label_apply n).comp hL)

theorem measurable_nodeLayer (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (s : List ℕ) :
    Measurable (fun p : ℝ × Fld U => nodeLayer U p.1 p.2 s) :=
  measurable_nodeLayer_of_state hF U s (measurable_nodeState hF U s)

theorem measurableSet_activeNode (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) (s : List ℕ) :
    MeasurableSet {p : ℝ × Fld U | ActiveNode U p.1 p.2 s} := by
  induction s with
  | nil => exact MeasurableSet.univ
  | cons n s ih =>
    exact ih.inter
      (((measurable_nodeState hF U s).fst.prodMk (measurable_nodeLayer hF U s))
        (P202.measurableSet_cellIndex n))

theorem measurable_nestingTree (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    (U : Window) :
    Measurable (fun p : ℝ × Fld U => fun s : List ℕ => nodeState U p.1 p.2 s) :=
  measurable_pi_iff.2 (measurable_nodeState hF U)

/-- Restarting at a vertex gives precisely the original descendants, with
the original field restricted once to that vertex. -/
theorem nodeState_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) :
    nodeState U c h (s ++ t) =
      nodeState (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    simp only [List.cons_append, nodeState, ih]
    rw [P202.restrict_restrict (node_domain_subset_root U c h t)
      (node_domain_subset_root (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s)]
    rw [ih]

theorem nodeLayer_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) :
    nodeLayer U c h (s ++ t) =
      nodeLayer (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s := by
  simp only [nodeLayer, nodeState_append]
  rw [P202.restrict_restrict (node_domain_subset_root U c h t)
    (node_domain_subset_root (nodeState U c h t).1 (nodeState U c h t).2
      (restrictField (nodeState U c h t).1 h) s)]
  rw [nodeState_append]

theorem activeNode_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) :
    ActiveNode U c h (s ++ t) ↔ ActiveNode U c h t ∧
      ActiveNode (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s := by
  induction s with
  | nil => simp only [List.nil_append, ActiveNode, and_true]
  | cons n s ih =>
    simp only [List.cons_append, ActiveNode, ih, nodeState_append,
      nodeLayer_append, and_assoc]

#print axioms measurable_nestingTree
#print axioms measurableSet_activeNode
#print axioms nodeState_append
#print axioms activeNode_append

end CriticalFK.P38
