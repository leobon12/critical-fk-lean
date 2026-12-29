import CriticalFK.P38NullTransfer
import CriticalFK.P201Good
import CriticalFK.S43Statements

/-! Every active domain in the nesting tree is a bounded disk. The regularity
of the selected layer is transferred through the conditional fresh fields. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

def RootRegular (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  P201.Reg U (rootLayer U c k)

theorem null_rootRegular (hF : TwoValuedFamilySpec twoValuedFamily) :
    NullLocalProperty RootRegular := by
  intro V hV μ hμ
  have hm := (measurable_fst.prodMk (P202.measurable_firstLayer hF V))
    (P201.meas_reg hV)
  convert hm.nullMeasurableSet (μ := μ) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_ofPred_eq, mem_preimage, hp, true_and,
      P202.firstLayer_of_le hp, RootRegular, rootLayer]
  · simp only [mem_ofPred_eq, mem_preimage, hp, false_and]

theorem ae_rootRegular (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), RootRegular U c k := by
  have hA := rootLayer_map hF hU c
  filter_upwards [ae_of_ae_map (measurable_id.prodMk hA.1).aemeasurable
    hA.2.2.2.1] with k hk
  exact ⟨hk.1.1, hk.1.2.1, hk.2.1, hk.2.2.1⟩

theorem node_boundedDisk_of_regular {U : Window} (hU : P25.BoundedDisk U)
    {c : ℝ} {k : Fld U}
    (hk : ∀ s, ActiveNode U c k s →
      RootRegular (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k)) :
    ∀ s, ActiveNode U c k s → S43.BoundedDisk (nodeState U c k s).1 := by
  intro s
  induction s with
  | nil => exact fun _ => hU
  | cons i s ih =>
    intro hs
    have hr := hk s hs.1
    exact boundedDisk_cell (ih hs.1)
      ((P201.validLayer_iff _ _).2 ⟨hr.1, hr.2.1⟩) hr.2.2.2 hs.2

theorem s43_ae_node_boundedDisk (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      S43.BoundedDisk (nodeState U c k s).1 := by
  filter_upwards [ae_all_node_properties_null h.1 (null_rootRegular h.1)
    (fun _ hV b => ae_rootRegular h.1 hV b) hU c] with k hk
  exact node_boundedDisk_of_regular hU hk

#print axioms s43_ae_node_boundedDisk

end CriticalFK.P38
