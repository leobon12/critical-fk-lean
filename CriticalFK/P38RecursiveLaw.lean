import CriticalFK.P38CellTransfer
import Mathlib.Data.List.Induction

/-! Countable recursive transfer of fresh-disk statements. The induction
uses the conditional law in the first cell, then restarts the actual
iteration there. It does not apply a deterministic-domain null-set theorem
directly to a random domain. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem nodeProperty_append {R : (U : Window) → ℝ → Fld U → Prop}
    (U : Window) (c : ℝ) (h : Fld U) (s t : List ℕ) :
    NodeProperty R (s ++ t) U c h ↔
      (ActiveNode U c h t → NodeProperty R s (nodeState U c h t).1
        (nodeState U c h t).2 (restrictField (nodeState U c h t).1 h)) := by
  simp only [NodeProperty, activeNode_append, nodeState_append,
    P202.restrict_restrict (node_domain_subset_root U c h t)
      (node_domain_subset_root (nodeState U c h t).1 (nodeState U c h t).2
        (restrictField (nodeState U c h t).1 h) s), and_imp]
  rw [nodeState_append]

theorem nodeProperty_singleton_append {R : (U : Window) → ℝ → Fld U → Prop}
    (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) (i : ℕ) :
    NodeProperty R (s ++ [i]) U c h ↔
      (CellIndex U (rootLayer U c h) i →
        NodeProperty R s (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
          (restrictField (cell U (rootLayer U c h) i) h)) := by
  rw [nodeProperty_append, nodeState_singleton, activeNode_singleton]

theorem ae_node_property (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k) (s : List ℕ) :
    ∀ U : Window, P25.BoundedDisk U → ∀ c : ℝ,
      ∀ᵐ h ∂gffLaw U (fun _ => c), NodeProperty R s U c h := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U hU c
    filter_upwards [hfresh U hU c] with h hh
    simpa only [NodeProperty, nodeState, ActiveNode, true_implies, P202.restrict_self] using hh
  | append_singleton s i ih =>
    intro U hU c
    filter_upwards [ae_cell_property hF (measurable_nodeProperty hF hR s) ih hU c]
      with h hh
    exact (nodeProperty_singleton_append U c h s i).2 (hh i)

/-- One event of full probability for every vertex of the nesting tree. -/
theorem ae_all_node_properties (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c h s →
      R (nodeState U c h s).1 (nodeState U c h s).2
        (restrictField (nodeState U c h s).1 h) :=
  ae_all_iff.2 fun s => ae_node_property hF hR hfresh s U hU c

#print axioms ae_node_property
#print axioms ae_all_node_properties

end CriticalFK.P38
