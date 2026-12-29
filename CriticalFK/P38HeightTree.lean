import CriticalFK.P38HeightCoupling
import IGBlueprint.Lib.N21_2AnchorRestrict

/-! Constant-height covariance at every active vertex. The local covariance
event is jointly measurable before it is applied in random domains. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem restrict_fieldHeightEquiv {U V : Window} (hVU : V ≤ U) (k : Fld U) (d : ℝ) :
    restrictField V (fieldHeightEquiv U d k) =
      fieldHeightEquiv V d (restrictField V k) :=
  Lib.N21_2.restrict_shift hVU k d

theorem cellIndex_of_trace_eq (U : Window) {A B : Layer} (hAB : A.trace = B.trace)
    (i : ℕ) : CellIndex U A i ↔ CellIndex U B i := by
  simp only [CellIndex, rawCell, hAB]

theorem cell_of_trace_eq (U : Window) {A B : Layer} (hAB : A.trace = B.trace)
    (i : ℕ) : cell U A i = cell U B i := by
  by_cases hi : CellIndex U A i
  · have hj := (cellIndex_of_trace_eq U hAB i).1 hi
    simp only [cell, if_pos hi, if_pos hj, rawCell, hAB]
  · have hj : ¬ CellIndex U B i := fun hj => hi ((cellIndex_of_trace_eq U hAB i).2 hj)
    simp only [cell, if_neg hi, if_neg hj]

theorem measurableSet_layer_trace_eq {Ω : Type*} [MeasurableSpace Ω]
    {F G : Ω → Layer} (hF : Measurable F) (hG : Measurable G) :
    MeasurableSet {ω | (F ω).trace = (G ω).trace} := by
  have he (ω : Ω) : (F ω).trace = (G ω).trace ↔
      ∀ i, ((F ω).trace ∩ P202.qBall i).Nonempty ↔
        ((G ω).trace ∩ P202.qBall i).Nonempty :=
    ⟨fun h i => by rw [h],
      closed_eq_of_qBall_hits (F ω).closed.isClosed (G ω).closed.isClosed⟩
  simp only [he, ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (hF (P202.measurable_layer_hit Metric.isOpen_ball)).iff
    (hG (P202.measurable_layer_hit Metric.isOpen_ball))

def HeightCompatible (d : ℝ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  (rootLayer U (c + d) (fieldHeightEquiv U d k)).trace = (rootLayer U c k).trace ∧
  ∀ i, CellIndex U (rootLayer U c k) i →
    (rootLayer U (c + d) (fieldHeightEquiv U d k)).label i = (rootLayer U c k).label i + d

theorem measurable_heightCompatible (hF : TwoValuedFamilySpec twoValuedFamily) (d : ℝ) :
    MeasurableLocalProperty (HeightCompatible d) := by
  intro V
  let A := P202.firstLayer V
  let B (p : Window × ℝ × Fld V) :=
    P202.firstLayer V (p.1, p.2.1 + d, fieldHeightEquiv V d p.2.2)
  have hA : Measurable A := P202.measurable_firstLayer hF V
  have hB : Measurable B := (P202.measurable_firstLayer hF V).comp
    (measurable_fst.prodMk ((measurable_snd.fst.add_const d).prodMk
      ((fieldHeightEquiv V d).measurable.comp measurable_snd.snd)))
  have ht := measurableSet_layer_trace_eq hB hA
  have hl : MeasurableSet {p : Window × ℝ × Fld V |
      ∀ i, CellIndex p.1 (A p) i → (B p).label i = (A p).label i + d} := by
    simp only [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact ((measurable_fst.prodMk hA) (P202.measurableSet_cellIndex i)).imp
      (measurableSet_eq_fun ((P202.measurable_label_apply i).comp hB)
        (((P202.measurable_label_apply i).comp hA).add_const d))
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  convert hle.inter (ht.inter hl) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp [hp, HeightCompatible, A, B, P202.firstLayer,
      restrict_fieldHeightEquiv hp, rootLayer]
  · simp only [mem_ofPred_eq, mem_inter_iff, hp, false_and]

theorem s43_ae_node_heightCompatible (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c d : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k) := by
  apply ae_all_node_properties h.1 (measurable_heightCompatible h.1 d) _ hU c
  intro V hV b
  have hgap : 0 < heightGap := by unfold heightGap; positivity
  exact s43_twoValued_heightShift h (Or.inl hV) b (2 * heightGap) (2 * heightGap) d
    (by positivity) (by positivity) (by linarith)

theorem heightCompatible_tree {U : Window} {c d : ℝ} {k : Fld U}
    (hh : ∀ s, ActiveNode U c k s →
      HeightCompatible d (nodeState U c k s).1 (nodeState U c k s).2
        (restrictField (nodeState U c k s).1 k)) (s : List ℕ) :
    (ActiveNode U (c + d) (fieldHeightEquiv U d k) s ↔ ActiveNode U c k s) ∧
    (ActiveNode U c k s → nodeState U (c + d) (fieldHeightEquiv U d k) s =
      ((nodeState U c k s).1, (nodeState U c k s).2 + d)) := by
  induction s with
  | nil => exact ⟨Iff.rfl, fun _ => rfl⟩
  | cons i s ih =>
    by_cases ha : ActiveNode U c k s
    · have he := ih.2 ha
      have ht := (hh s ha).1
      have hl := (hh s ha).2
      have hL : nodeLayer U (c + d) (fieldHeightEquiv U d k) s =
          rootLayer (nodeState U c k s).1 ((nodeState U c k s).2 + d)
            (fieldHeightEquiv (nodeState U c k s).1 d
              (restrictField (nodeState U c k s).1 k)) := by
        simp only [nodeLayer, he]
        rw [he]
        rw [restrict_fieldHeightEquiv (node_domain_subset_root U c k s)]
      have hi : CellIndex (nodeState U (c + d) (fieldHeightEquiv U d k) s).1
          (nodeLayer U (c + d) (fieldHeightEquiv U d k) s) i ↔
          CellIndex (nodeState U c k s).1 (nodeLayer U c k s) i := by
        rw [he, hL]
        exact cellIndex_of_trace_eq _ ht i
      refine ⟨by simp only [ActiveNode, ih.1, hi], ?_⟩
      intro hs
      change (cell _ (nodeLayer U (c + d) (fieldHeightEquiv U d k) s) i,
        (nodeLayer U (c + d) (fieldHeightEquiv U d k) s).label i) =
        (cell _ (nodeLayer U c k s) i, (nodeLayer U c k s).label i + d)
      rw [he, hL]
      exact Prod.ext (cell_of_trace_eq _ ht i) (hl i hs.2)
    · refine ⟨?_, fun hs => (ha hs.1).elim⟩
      simp only [ActiveNode, ih.1, ha, false_and]

#print axioms s43_ae_node_heightCompatible
#print axioms heightCompatible_tree

end CriticalFK.P38
