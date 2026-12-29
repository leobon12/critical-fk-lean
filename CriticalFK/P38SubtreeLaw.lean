import CriticalFK.P38SubtreeReadout
import CriticalFK.P38LayerFibre
import CriticalFK.P38ConditionalCells

/-! The conditional restriction law for the GFF readout. The two-valued
coupling and its jointly measurable family are explicit inputs. No CLE or
Brownian soup identification is assumed in these statements. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical

namespace CriticalFK.P38
open S10 ST3

abbrev rootLayer (U : Window) (c : ℝ) : Fld U → Layer :=
  twoValued U c (2 * heightGap) (2 * heightGap)

theorem measurable_rootLayer (hF : TwoValuedFamilySpec twoValuedFamily)
    (U : Window) (c : ℝ) : Measurable (rootLayer U c) := by
  have hp : Measurable (fun h : Fld U => (c, h)) :=
    measurable_const.prodMk measurable_id
  convert (measurable_nodeLayer hF U []).comp hp using 1
  funext h
  simp only [nodeLayer, nodeState, P202.restrict_self, Function.comp_apply, rootLayer]

theorem measurable_nestingCollectionReader_at (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Measurable (nestingCollectionReader U c) := by
  have hp : Measurable (fun h : Fld U => (c, h)) :=
    measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (measurable_nestingCollectionReader hF hU).comp hp

theorem subtree_eq_in_fibre {U : Window} {c : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    {h : Fld U} (hh : ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      rootLayer U c k = rootLayer U c h)
    {i : ℕ} (hi : CellIndex U (rootLayer U c h) i) :
    ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      nestingSubtreeReader U c k [i] =
        nestingCollectionReader (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
          (restrictField (cell U (rootLayer U c h) i) k) := by
  filter_upwards [hh] with k hk
  have hik : CellIndex U (rootLayer U c k) i := by rw [hk]; exact hi
  rw [nestingSubtreeReader_singleton U c k i hik]
  change nestingCollectionReader (cell U (rootLayer U c k) i) ((rootLayer U c k).label i)
    (restrictField (cell U (rootLayer U c k) i) k) = _
  rw [hk]

/-- Given the first labelled layer, any finite list of active subtrees has
the product of its fresh-disk readout laws. The fields are conditioned on
the complete layer, and the subtree maps use their own original nesting. -/
theorem fibre_subtrees_product (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (hUa : ZBAdmissible U)
    {c : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P)
    (hgraph : P = (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ (n : ℕ) (i : Fin n → ℕ),
      Function.Injective i → (∀ j, CellIndex U (rootLayer U c h) (i j)) →
      (P202.fibre U P (rootLayer U c h)).map
        (fun k => fun j => nestingSubtreeReader U c k [i j]) =
      Measure.pi (fun j =>
        (gffLaw (cell U (rootLayer U c h) (i j))
          (fun _ => (rootLayer U c h).label (i j))).map
        (nestingCollectionReader (cell U (rootLayer U c h) (i j))
          ((rootLayer U c h).label (i j)))) := by
  have hm := measurable_rootLayer hF U c
  have hp := fibre_cell_readouts_product hUa hP
  have heq := congrArg (fun Q : Measure (Fld U × Layer) => ae Q) hgraph
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable (heq ▸ hp)
  filter_upwards [hr, fibre_graph hm hgraph] with h hh hg n i hi ha
  let C (j : Fin n) := cell U (rootLayer U c h) (i j)
  let l (j : Fin n) := (rootLayer U c h).label (i j)
  let F (j : Fin n) := nestingCollectionReader (C j) (l j)
  have hFm (j : Fin n) : Measurable (F j) :=
    measurable_nestingCollectionReader_at hF (hU.subset (cell_subset U _ _)) _
  have he := hh n i hi ha (fun _ => LoopCollection) F hFm
  refine Eq.trans ?_ he
  apply Measure.map_congr
  have hs : ∀ j, ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      nestingSubtreeReader U c k [i j] = F j (restrictField (C j) k) :=
    fun j => subtree_eq_in_fibre hg (ha j)
  filter_upwards [ae_all_iff.2 hs] with k hk
  exact funext hk

/-- The independence statement on the same actual subtree maps. -/
theorem fibre_subtrees_independent (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (hUa : ZBAdmissible U)
    {c : ℝ} {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    (hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P)
    (hgraph : P = (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ (n : ℕ) (i : Fin n → ℕ),
      Function.Injective i → (∀ j, CellIndex U (rootLayer U c h) (i j)) →
      iIndepFun (fun j k => nestingSubtreeReader U c k [i j])
        (P202.fibre U P (rootLayer U c h)) := by
  have hm := measurable_rootLayer hF U c
  have hp := fibre_cell_readouts_independent hUa hP
  have heq := congrArg (fun Q : Measure (Fld U × Layer) => ae Q) hgraph
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable (heq ▸ hp)
  filter_upwards [hr, fibre_graph hm hgraph] with h hh hg n i hi ha
  let C (j : Fin n) := cell U (rootLayer U c h) (i j)
  let F (j : Fin n) := nestingCollectionReader (C j) ((rootLayer U c h).label (i j))
  have hFm (j : Fin n) : Measurable (F j) :=
    measurable_nestingCollectionReader_at hF (hU.subset (cell_subset U _ _)) _
  apply (hh n i hi (fun _ => LoopCollection) F hFm).congr
  intro j
  exact Filter.EventuallyEq.symm (subtree_eq_in_fibre hg (ha j))

#print axioms fibre_subtrees_product
#print axioms fibre_subtrees_independent

end CriticalFK.P38
