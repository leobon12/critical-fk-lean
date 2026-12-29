import CriticalFK.P203FairSubtrees
import Mathlib.Probability.Independence.InfinitePi

/-! Conditional law of all oriented descendant trees, including the empty
slots. The countable product depends only on the unsigned first layer. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

theorem signedSubtreeSystem_inactive {U : Window} {c : ℝ} {h : Fld U}
    {t : List ℕ} (ht : ¬ ActiveNode U c h t) :
    signedSubtreeSystem U c h t = fun _ => none := by
  funext n
  unfold signedSubtreeSystem
  cases Encodable.decode₂ (List ℕ) n with
  | none => rfl
  | some s =>
    have hs : ¬ ActiveNode U c h (s ++ t) :=
      fun hs => ht ((activeNode_append U c h s t).1 hs).1
    simp only [hs, and_false, ↓reduceIte]

def allDirectedSubtrees (U : Window) (c : ℝ) (h : Fld U) : ℕ → WallSystem :=
  fun i => eraseLevels (signedSubtreeSystem U c h [i])

theorem measurable_allDirectedSubtrees (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ) :
    Measurable (allDirectedSubtrees U c) := by
  apply measurable_pi_iff.2
  intro i
  exact measurable_eraseLevels.comp
    ((measurable_signedSubtreeSystem hF.1 hU [i]).comp
      (measurable_const.prodMk measurable_id))

def directedCellReadout (U : Window) (A : Layer) (i : ℕ) :
    Fld (cell U A i) → WallSystem :=
  if CellIndex U A i then directedDiskSystem (cell U A i) (A.label i)
  else fun _ _ => none

theorem measurable_directedCellReadout (hF : S43.U6_1a)
    {U : Window} (hU : Bornology.IsBounded (points U)) (A : Layer) (i : ℕ) :
    Measurable (directedCellReadout U A i) := by
  unfold directedCellReadout
  split_ifs
  · exact (measurable_directedDiskSystem hF (hU.subset (cell_subset U A i))).comp
      (measurable_const.prodMk measurable_id)
  · exact measurable_const

theorem directed_subtree_readout_in_fibre {U : Window} {c : ℝ}
    {P : Measure (Fld U × Layer)} [IsProbabilityMeasure P]
    {h : Fld U} (hg : ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      rootLayer U c k = rootLayer U c h) (i : ℕ) :
    ∀ᵐ k ∂P202.fibre U P (rootLayer U c h),
      allDirectedSubtrees U c k i =
        directedCellReadout U (rootLayer U c h) i
          (restrictField (cell U (rootLayer U c h) i) k) := by
  by_cases hi : CellIndex U (rootLayer U c h) i
  · filter_upwards [signed_subtree_eq_in_fibre hg hi] with k hk
    simp only [allDirectedSubtrees, directedCellReadout, if_pos hi, hk,
      directedDiskSystem]
  · filter_upwards [hg] with k hk
    have ha : ¬ ActiveNode U c k [i] := by
      intro ha
      have hai : CellIndex U (rootLayer U c k) i := (activeNode_singleton U c k i).1 ha
      exact hi (hk ▸ hai)
    simp only [allDirectedSubtrees, signedSubtreeSystem_inactive ha,
      directedCellReadout, if_neg hi]
    rfl

theorem fibre_allDirectedSubtrees_independent (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      iIndepFun (fun i k => allDirectedSubtrees U c k i)
        (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)) := by
  let P := signedRootCoupling U c
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map hF.1 hU c).2
  letI : IsProbabilityMeasure P := hP.1
  have hm := measurable_rootLayer hF.1 U c
  have hp := fibre_cell_readouts_independent (LQGMetric.zbAdmissible_of_isBounded hU.2) hP
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hp
  filter_upwards [hr, fibre_graph (P := P) hm rfl] with h hh hg
  rw [iIndepFun_iff_finset]
  intro s
  let e := (Fintype.equivFin s).symm
  have hi : Function.Injective (fun j => (e j).val) :=
    Subtype.val_injective.comp e.injective
  have hind := hh (Fintype.card s) (fun j => (e j).val) hi
    (fun _ => WallSystem) (fun j => directedCellReadout U (rootLayer U c h) (e j).val)
    (fun j => measurable_directedCellReadout hF hU.2 _ _)
  apply iIndepFun.of_precomp e.surjective
  apply hind.congr
  intro j
  exact Filter.EventuallyEq.symm (directed_subtree_readout_in_fibre hg (e j).val)

def directedCellLaw (U : Window) (A : Layer) (i : ℕ) : Measure WallSystem :=
  if CellIndex U A i then
    (gffLaw (cell U A i) (fun _ => 0)).map (directedDiskSystem (cell U A i) 0)
  else Measure.dirac (fun _ => none)

theorem directedCellLaw_trace {U : Window} {A B : Layer}
    (ht : A.trace = B.trace) (i : ℕ) :
    directedCellLaw U A i = directedCellLaw U B i := by
  unfold directedCellLaw
  rw [cell_of_trace_eq U ht i]
  simp only [cellIndex_of_trace_eq U ht]

theorem fibre_allDirectedSubtrees_marginals (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ i,
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
        (fun k => allDirectedSubtrees U c k i) = directedCellLaw U (rootLayer U c h) i := by
  let P := signedRootCoupling U c
  have hP : TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) P :=
    (rootLayer_map hF.1 hU c).2
  letI : IsProbabilityMeasure P := hP.1
  have hm := measurable_rootLayer hF.1 U c
  have hc := P202.fibre_cell (LQGMetric.zbAdmissible_of_isBounded hU.2) hP
  have hr := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hc
  have hgeo := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hP.2.2.1
  filter_upwards [hr, fibre_graph (P := P) hm rfl, hgeo] with h hh hg hx i
  rw [Measure.map_congr (directed_subtree_readout_in_fibre hg i)]
  by_cases hi : CellIndex U (rootLayer U c h) i
  · have hC := boundedDisk_cell hU hx.1 hx.2.2.1 hi
    simp only [directedCellReadout, directedCellLaw, if_pos hi]
    have hd : Measurable (directedDiskSystem (cell U (rootLayer U c h) i)
        ((rootLayer U c h).label i)) :=
      (measurable_directedDiskSystem hF hC.2).comp
        (measurable_const.prodMk measurable_id)
    have he := Measure.map_map (μ := P202.fibre U P (rootLayer U c h)) hd
      (Lib.N2_3R.measurable_restrictField (P202.cell_le' U (rootLayer U c h) i))
    exact he.symm.trans ((congrArg (fun μ => μ.map
      (directedDiskSystem (cell U (rootLayer U c h) i) ((rootLayer U c h).label i)))
      (hh i hi)).trans (directedDiskSystem_law_independent_height hF hC _))
  · simp only [directedCellReadout, directedCellLaw, if_neg hi]
    simp only [Measure.map_const, measure_univ, one_smul]

theorem fibre_allDirectedSubtrees_product (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
    ∀ᵐ h ∂gffLaw U (fun _ => c),
      (P202.fibre U (signedRootCoupling U c) (rootLayer U c h)).map
        (allDirectedSubtrees U c) =
        Measure.infinitePi (directedCellLaw U (rootLayer U c h)) := by
  letI : IsProbabilityMeasure (signedRootCoupling U c) := (rootLayer_map hF.1 hU c).2.1
  filter_upwards [fibre_allDirectedSubtrees_independent hF hU c,
    fibre_allDirectedSubtrees_marginals hF hU c] with h hh hm
  have he := hh.map_fun_eq_infinitePi_map
    (fun i => (measurable_pi_apply i).comp (measurable_allDirectedSubtrees hF hU.2 c))
  exact he.trans (congrArg Measure.infinitePi (funext hm))

end CriticalFK.P203
