import CriticalFK.P38CellContainment
import CriticalFK.P38DiskGeometry

/-! Compact containment at every active vertex of the nested construction.
The event is observable through the closed boundary and the closed
complement of the parent window. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10 Lib.N11_4.ChoiceMeas

theorem hits_window_complement {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω → Window} (hW : Measurable W) :
    Hits fun ω => (onSphere (W ω))ᶜ := by
  intro O hO
  by_cases hp : pole ∈ O
  · have he : {ω | ((onSphere (W ω))ᶜ ∩ O).Nonempty} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      refine ⟨pole, ?_, hp⟩
      rintro ⟨z, _, he⟩
      exact OnePoint.coe_ne_infty z he
    rw [he]
    exact MeasurableSet.univ
  · have he : {ω | ((onSphere (W ω))ᶜ ∩ O).Nonempty} =
        W ⁻¹' {V | (IGBlueprint.pt ⁻¹' O \ points V).Nonempty} := by
      ext ω
      constructor
      · rintro ⟨p, hpw, hpo⟩
        induction p using OnePoint.rec with
        | infty => exact (hp hpo).elim
        | coe z => exact ⟨z, hpo, fun hz => hpw ⟨z, hz, rfl⟩⟩
      · rintro ⟨z, hzo, hzw⟩
        refine ⟨IGBlueprint.pt z, ?_, hzo⟩
        rintro ⟨w, hw, he⟩
        exact hzw (OnePoint.coe_injective he ▸ hw)
    rw [he]
    exact hW (P202.meas_miss_window (hO.preimage OnePoint.continuous_coe))

theorem closure_inside_iff_boundary_disjoint {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B) :
    closure A ⊆ B ↔ Disjoint (frontier A) Bᶜ := by
  rw [disjoint_compl_right_iff_subset, closure_eq_self_union_frontier, union_subset_iff]
  exact and_iff_right hAB

def ChildrenInside (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  CellsInside U (rootLayer U c k)

theorem null_childrenInside (hF : TwoValuedFamilySpec twoValuedFamily) :
    NullLocalProperty ChildrenInside := by
  intro V hV μ hμ
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  let C (p : Window × ℝ × Fld V) (i : ℕ) := guardedCell V p i
  have hsub (p : Window × ℝ × Fld V) (i : ℕ) :
      onSphere (C p i) ⊆ onSphere p.1 := by
    apply image_mono
    unfold C guardedCell
    split_ifs
    · exact cell_subset _ _ _
    · exact empty_subset _
  have hm := measurable_fst.prodMk (P202.measurable_firstLayer hF V)
  have hc (i : ℕ) : MeasurableSet {p : Window × ℝ × Fld V |
      closure (onSphere (C p i)) ⊆ onSphere p.1} := by
    simp_rw [closure_inside_iff_boundary_disjoint (hsub _ i)]
    exact measurableSet_disjoint
      (hits_windowBoundary (measurable_guardedCell hF V i)
        (fun p => hV.subset (guardedCell_le V p i)))
      (hits_window_complement measurable_fst) (fun _ => isClosed_frontier)
      (fun p => (sphereWindow_isOpen p.1).isClosed_compl)
  have hi (i : ℕ) :=
    (hm (P202.measurableSet_cellIndex i)).imp (hc i)
  convert (hle.inter (MeasurableSet.iInter hi)).nullMeasurableSet using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, hp, true_and,
      C, guardedCell, ite_true, P202.firstLayer_of_le hp,
      ChildrenInside, CellsInside, rootLayer]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

theorem ae_childClosureInside (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ChildClosureInside U c k := by
  have hall := ae_all_node_properties_null hF (null_childrenInside hF)
    (fun V hV c => ae_cellsInside hV c (rootLayer_map hF hV c)) hU c
  filter_upwards [hall] with k hk s i hi
  exact hk s hi.1 i hi.2

theorem s43_ae_nested_boundaries_disjoint (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), Pairwise (fun s t : ActiveIndex U c k =>
      Disjoint (frontier (onSphere (nodeState U c k s).1))
        (frontier (onSphere (nodeState U c k t).1))) := by
  filter_upwards [ae_childClosureInside h.1 hU c, s43_ae_sibling_boundaries h hU c]
    with k hc hs
  exact nesting_boundaries_disjoint hc (fun s i j hi hj hij =>
    (hs s hi.1).2 i j hi hj hij)

theorem s43_disk_exists_unique_of_shrink (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U)
    (hb : ∀ᵐ k ∂gffLaw U (fun _ => 0), BranchesShrink U 0 k) :
    ∃! ν : ProbabilityMeasure ST3.LoopCollection,
      S43.IsNestedCLE4In (onSphere U) ν :=
  s43_disk_exists_unique_of_inside_shrink h hU (ae_childClosureInside h.1 hU 0) hb

#print axioms ae_childClosureInside
#print axioms s43_ae_nested_boundaries_disjoint
#print axioms s43_disk_exists_unique_of_shrink

end CriticalFK.P38
