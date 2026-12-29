import CriticalFK.P38AmbientTree
import CriticalFK.P38SubtreeLaw
import CriticalFK.P38GraphTransfer
import CriticalFK.P202Cells

/-! Fresh-field statements in the first random cells. Boundedness of the
caller and the conditional Gaussian prescription supply the admissible
domain and field law; no signed-CLE theorem is assumed. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem boundedDisk_of_dirichlet {U : Window} (hU : IsDirichletDomain U)
    (hb : Bornology.IsBounded (points U)) : P25.BoundedDisk U := by
  rcases hU with hU | hU
  · exact hU
  · have hh := hb.union (P202.bounded_compl hU)
    rw [union_compl_self] at hh
    exact (NoncompactSpace.noncompact_univ
      (Metric.isCompact_of_isClosed_isBounded isClosed_univ hh)).elim

theorem boundedDisk_cell {U : Window} (hU : P25.BoundedDisk U) {A : Layer}
    (hA : ValidLayer U A) (hc : IsConnected (A.trace ∪ (points U)ᶜ))
    {i : ℕ} (hi : CellIndex U A i) : P25.BoundedDisk (cell U A i) :=
  boundedDisk_of_dirichlet
    (P202.dirichlet_cell (Or.inl hU) hc (hU.2.closure.subset hA.2.1) hi)
    (hU.2.subset (cell_subset U A i))

theorem rootLayer_map (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    TwoValuedMap U c (2 * heightGap) (2 * heightGap) (rootLayer U c) := by
  have hgap : 0 < heightGap := by unfold heightGap; positivity
  exact hF.1 U (Or.inl hU) c _ _ (by positivity) (by positivity) (by linarith)

theorem localProperty_at {R : (U : Window) → ℝ → Fld U → Prop}
    (hR : MeasurableLocalProperty R) (U : Window) (c : ℝ) :
    MeasurableSet {h : Fld U | R U c h} := by
  have hm : Measurable (fun h : Fld U => ((U, c, h) : Window × ℝ × Fld U)) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  convert hm (hR U) using 1
  ext h
  simp only [mem_ofPred_eq, mem_preimage, P202.restrict_self, le_refl, true_and]

theorem measurableSet_cellProperty {R : (U : Window) → ℝ → Fld U → Prop}
    (hR : MeasurableLocalProperty R) (U : Window) (i : ℕ) :
    MeasurableSet {p : Layer × Fld U | CellIndex U p.1 i →
      R (cell U p.1 i) (p.1.label i) (restrictField (cell U p.1 i) p.2)} := by
  have hA : Measurable (fun p : Layer × Fld U => (U, p.1)) :=
    measurable_const.prodMk measurable_fst
  have hc := (P202.measurable_cell i).comp hA
  have hl : Measurable (fun p : Layer × Fld U => p.1.label i) :=
    (P202.measurable_label_apply i).comp measurable_fst
  have hh := (hc.prodMk (hl.prodMk measurable_snd)) (hR U)
  convert (hA (P202.measurableSet_cellIndex i)).compl.union hh using 1
  ext p
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
    Function.comp_apply, P202.cell_le', true_and, or_iff_not_imp_left, not_not]

/-- A theorem valid almost surely for every deterministic fresh disk is
valid in every first-generation cell of the actual field, provided its
random-domain event is measurable. -/
theorem ae_cell_property (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (U : Window) → ℝ → Fld U → Prop} (hR : MeasurableLocalProperty R)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → ∀ c : ℝ,
      ∀ᵐ k ∂gffLaw V (fun _ => c), R V c k)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i, CellIndex U (rootLayer U c h) i →
      R (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
        (restrictField (cell U (rootLayer U c h) i) h) := by
  let P := (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))
  have hP := (rootLayer_map hF hU c).2
  have : IsProbabilityMeasure P := hP.1
  apply ae_all_iff.2
  intro i
  apply ae_graph_of_fibre (measurable_rootLayer hF U c) (P := P) rfl
    (measurableSet_cellProperty hR U i)
  filter_upwards [hP.2.2.1, P202.fibre_cell (P202.admissible_of_dirichlet (Or.inl hU)) hP]
    with x hx hcell
  by_cases hi : CellIndex U x.2 i
  · have hV := boundedDisk_cell hU hx.1 hx.2.2.1 hi
    have hh := hfresh (cell U x.2 i) hV (x.2.label i)
    rw [← hcell i hi] at hh
    have hr := ae_of_ae_map (Lib.N2_3R.measurable_restrictField (P202.cell_le' U x.2 i)).aemeasurable hh
    exact hr.mono fun k hk _ => hk
  · exact ae_of_all _ fun _ h => (hi h).elim

#print axioms boundedDisk_cell
#print axioms rootLayer_map
#print axioms ae_cell_property

end CriticalFK.P38
