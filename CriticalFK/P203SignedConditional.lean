import CriticalFK.P203SignedDiskLaw
import CriticalFK.P38ConditionalCells
import CriticalFK.P38LayerFibre

/-! Conditional independence of the complete field and signed descendant
readouts in a finite selection of first-layer cells. The cells are fixed
only after conditioning on the complete labelled first layer. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P203
open S10 P38

theorem signedSubtreeSystem_singleton (U : Window) (c : ℝ) (h : Fld U) (i : ℕ)
    (hi : CellIndex U (rootLayer U c h) i) :
    signedSubtreeSystem U c h [i] =
      signedDiskSystem (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
        (restrictField (cell U (rootLayer U c h) i) h) := by
  rw [signedSubtreeSystem_eq U c h [i] ((activeNode_singleton U c h i).2 hi),
    nodeState_singleton]

theorem signed_subtree_eq_in_fibre {U : Window} {c : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    {h : Fld U} (hh : ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      rootLayer U c k = rootLayer U c h)
    {i : ℕ} (hi : CellIndex U (rootLayer U c h) i) :
    ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      signedSubtreeSystem U c k [i] =
        signedDiskSystem (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)
          (restrictField (cell U (rootLayer U c h) i) k) := by
  filter_upwards [hh] with k hk
  have hik : CellIndex U (rootLayer U c k) i := by rw [hk]; exact hi
  rw [signedSubtreeSystem_singleton U c k i hik, hk]

def signedRootCoupling (U : Window) (c : ℝ) : Measure (Fld U × Layer) :=
  (gffLaw U (fun _ => c)).map (fun h => (h, rootLayer U c h))

/-- For every finite injective list of occupied cells, the joint conditional
law of the fields and their actual signed subtrees is the product of the
fresh disk graph laws. No assumption about fair signs is used here. -/
theorem fibre_signedSamples_product (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ (n : ℕ) (i : Fin n → ℕ),
      Function.Injective i → (∀ j, CellIndex U (rootLayer U c h) (i j)) →
      let C := fun j => cell U (rootLayer U c h) (i j)
      let l := fun j => (rootLayer U c h).label (i j)
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
        (fun k => fun j => (restrictField (C j) k, signedSubtreeSystem U c k [i j])) =
      Measure.pi (fun j => (gffLaw (C j) (fun _ => l j)).map (signedDiskSample (C j) (l j))) := by
  let P := signedRootCoupling U c
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map hF.1 hU c).2
  letI : IsProbabilityMeasure P := hP.1
  have hm := measurable_rootLayer hF.1 U c
  have hp := fibre_cell_readouts_product (LQGMetric.zbAdmissible_of_isBounded hU.2) hP
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hp
  filter_upwards [hr, fibre_graph (P := P) hm rfl] with h hh hg n i hi ha
  let C (j : Fin n) := cell U (rootLayer U c h) (i j)
  let l (j : Fin n) := (rootLayer U c h).label (i j)
  let F (j : Fin n) := signedDiskSample (C j) (l j)
  have hFm (j : Fin n) : Measurable (F j) :=
    measurable_signedDiskSample hF (hU.2.subset (cell_subset U _ _)) _
  have he := hh n i hi ha (fun j => Fld (C j) × WallSystem) F hFm
  refine Eq.trans ?_ he
  apply Measure.map_congr
  have hs : ∀ j, ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      signedSubtreeSystem U c k [i j] =
        signedDiskSystem (C j) (l j) (restrictField (C j) k) :=
    fun j => signed_subtree_eq_in_fibre hg (ha j)
  filter_upwards [ae_all_iff.2 hs] with k hk
  exact funext fun j => Prod.ext rfl (hk j)

theorem fibre_signedSamples_independent (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ (n : ℕ) (i : Fin n → ℕ),
      Function.Injective i → (∀ j, CellIndex U (rootLayer U c h) (i j)) →
      iIndepFun (fun j k =>
        (restrictField (cell U (rootLayer U c h) (i j)) k,
          signedSubtreeSystem U c k [i j]))
        (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)) := by
  let P := signedRootCoupling U c
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map hF.1 hU c).2
  letI : IsProbabilityMeasure P := hP.1
  have hm := measurable_rootLayer hF.1 U c
  have hp := fibre_cell_readouts_independent (LQGMetric.zbAdmissible_of_isBounded hU.2) hP
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hp
  filter_upwards [hr, fibre_graph (P := P) hm rfl] with h hh hg n i hi ha
  let C (j : Fin n) := cell U (rootLayer U c h) (i j)
  let F (j : Fin n) := signedDiskSample (C j) ((rootLayer U c h).label (i j))
  have hFm (j : Fin n) : Measurable (F j) :=
    measurable_signedDiskSample hF (hU.2.subset (cell_subset U _ _)) _
  apply (hh n i hi (fun j => Fld (C j) × WallSystem) F hFm).congr
  intro j
  filter_upwards [signed_subtree_eq_in_fibre hg (ha j)] with k hk
  exact Prod.ext rfl hk.symm

end CriticalFK.P203
