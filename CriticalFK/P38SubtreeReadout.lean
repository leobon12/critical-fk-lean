import CriticalFK.P38ReadoutMeas

/-! Exact restriction to a subtree of the GFF nesting construction. The
root boundary of the selected subtree is excluded, just as in a fresh disk. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

def nestingSubtreeReader (U : Window) (c : ℝ) (h : Fld U) (t : List ℕ) : LoopCollection :=
  selectedLoopCollection (fun s => s ≠ [] ∧ ActiveNode U c h (s ++ t))
    (fun s => nestingLoopReader U c h (s ++ t))

theorem nestingLoopReader_append (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) :
    nestingLoopReader U c h (s ++ t) =
      nestingLoopReader (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s := by
  unfold nestingLoopReader
  rw [nodeState_append]

theorem nestingSubtreeReader_eq (U : Window) (c : ℝ) (h : Fld U) (t : List ℕ)
    (ht : ActiveNode U c h t) :
    nestingSubtreeReader U c h t =
      nestingCollectionReader (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) := by
  unfold nestingSubtreeReader nestingCollectionReader
  congr 1
  · funext s
    exact propext (by rw [activeNode_append]; simp only [ht, true_and])
  · funext s
    exact nestingLoopReader_append U c h s t

theorem measurable_nestingSubtreeReader
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (t : List ℕ) :
    Measurable (fun p : ℝ × Fld U => nestingSubtreeReader U p.1 p.2 t) :=
  measurable_selectedLoopCollection
    (fun s => (MeasurableSet.const _).inter (measurableSet_activeNode hF U (s ++ t)))
    (fun s => measurable_nestingLoopReader hF hU (s ++ t))

theorem nodeState_singleton (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    nodeState U c h [n] =
      (S10.cell U (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h) n,
        (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h).label n) := by
  simp only [nodeState, P202.restrict_self]

theorem activeNode_singleton (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) :
    ActiveNode U c h [n] ↔
      S10.CellIndex U (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h) n := by
  simp only [ActiveNode, nodeState, nodeLayer, P202.restrict_self, true_and]

theorem nestingSubtreeReader_singleton (U : Window) (c : ℝ) (h : Fld U) (n : ℕ)
    (hn : S10.CellIndex U (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h) n) :
    nestingSubtreeReader U c h [n] =
      nestingCollectionReader
        (S10.cell U (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h) n)
        ((S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h).label n)
        (restrictField
          (S10.cell U (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap) h) n) h) := by
  rw [nestingSubtreeReader_eq U c h [n] ((activeNode_singleton U c h n).2 hn),
    nodeState_singleton]

#print axioms nestingSubtreeReader_eq
#print axioms measurable_nestingSubtreeReader
#print axioms nestingSubtreeReader_singleton

end CriticalFK.P38
