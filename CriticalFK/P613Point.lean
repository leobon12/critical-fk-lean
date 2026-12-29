import CriticalFK.P25Exist
import CriticalFK.P201Ext
import CriticalFK.P38S43Readout

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P613
open S10 ST3

theorem family_spec : TwoValuedFamilySpec twoValuedFamily :=
  P201.family P25.exists_twoValuedMap

def PointChild (z : ℂ) (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  z ∈ points U → ∃ i, z ∈ points (cell U (P38.rootLayer U c h) i)

theorem measurable_pointChild (z : ℂ) : P38.MeasurableLocalProperty (PointChild z) := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hm : Measurable (fun p : Window × ℝ × Fld V => ((p.1, P202.firstLayer V p), z)) :=
    (measurable_fst.prodMk (P202.measurable_firstLayer family_spec V)).prodMk
    (measurable_const (a := z))
  have hi := MeasurableSet.iUnion fun i => hm (P202.measurableSet_mem_cell i)
  have hz : MeasurableSet {p : Window × ℝ × Fld V | z ∈ points p.1} :=
    (measurable_fst.prodMk (measurable_const (a := z))) MoT.S05M2.meas_mem
  convert hle.inter (hz.compl.union hi) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, true_and, mem_iUnion, mem_preimage,
      mem_union, mem_compl_iff, P202.firstLayer_of_le hp, PointChild, P38.rootLayer,
      or_iff_not_imp_left, not_not]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

theorem ae_pointChild (z : ℂ) (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), PointChild z U c h := by
  by_cases hz : z ∈ points U
  · have hF := P38.rootLayer_map family_spec hU c
    have hg : 0 < 2 * heightGap := mul_pos (by norm_num) P25.lm4_pos
    have hh := P201.point_null hU hg hg hF.2 hz
    filter_upwards [ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hh]
      with h hh
    exact fun _ => P202.exists_cell ⟨hz, hh⟩
  · exact ae_of_all _ fun _ h => (hz h).elim

theorem ae_point_children {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (z : ℂ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ s,
      S43.ActiveNode U c h s → z ∈ points (S43.nodeState U c h s).1 →
        ∃ i, S43.ActiveNode U c h (i :: s) ∧
          z ∈ points (S43.nodeState U c h (i :: s)).1 := by
  filter_upwards [P38.ae_all_node_properties family_spec (measurable_pointChild z)
    (ae_pointChild z) hU c] with h hh s hs hz
  have hsp := (P38.s43_activeNode U c h s).1 hs
  rw [P38.s43_nodeState] at hz
  obtain ⟨i, hi⟩ := hh s hsp hz
  refine ⟨i, ⟨hs, ?_⟩, ?_⟩
  · rw [P38.s43_nodeState, P38.s43_nodeLayer]
    exact P202.index_of_mem hi
  · change z ∈ points (S43.nodeState U c h (i :: s)).1
    rw [P38.s43_nodeState]
    exact hi

#print axioms ae_point_children
end CriticalFK.P613
