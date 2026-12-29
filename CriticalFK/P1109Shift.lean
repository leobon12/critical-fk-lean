import CriticalFK.P1077Plan
import CriticalFK.P38HeightCoupling
import CriticalFK.P209Glue
import CriticalFK.P209Plate
import CriticalFK.P220SideLaw
import CriticalFK.P206SideFullKernel

/-! One conull carrier for all integer shifts of the first layer on both
sides of a wall, and its transfer to the counted walls. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1109
open S10 P801 P1013 P1077

/-- The first layer read after a shift of the whole-plane field by `d`. -/
def shifted (s : Side) (d : ℝ) (x : S10.Wall × PlaneField) : Layer :=
  twoValued (sideWindow x.1 s) (x.1.datum s + d) (2 * heightGap) (2 * heightGap)
    (restrictField (sideWindow x.1 s) (P38.fieldHeightEquiv ⊤ d x.2))

theorem measurable_shifted (hF : S43.U6_1a) (s : Side) (d : ℝ) :
    Measurable (shifted s d) := by
  have h1 : Measurable fun x : S10.Wall × PlaneField =>
      ((sideWindow x.1 s, x.1.datum s + d, 2 * heightGap, 2 * heightGap,
        P38.fieldHeightEquiv ⊤ d x.2) : Window × ℝ × ℝ × ℝ × Fld ⊤) :=
    ((P206.measurable_sideWindow s).comp measurable_fst).prodMk
      ((((P220.measurable_datum s).comp measurable_fst).add_const d).prodMk
        (measurable_const.prodMk (measurable_const.prodMk
          ((P38.fieldHeightEquiv ⊤ d).measurable.comp measurable_snd))))
  have h2 := (hF.1.2 ⊤).comp h1
  convert h2 using 1
  funext x
  exact (ite_eq_left (show sideWindow x.1 s ≤ ⊤ from le_top)).symm

theorem restrict_shift (U : Window) (d : ℝ) (h : PlaneField) :
    restrictField U (P38.fieldHeightEquiv ⊤ d h) =
      P38.fieldHeightEquiv U d (restrictField U h) := by
  apply Lib.N25_2.fld_ext
  intro φ
  rw [P38.fieldHeightEquiv_apply, Lib.N2_3R.restrictField_apply le_top,
    Lib.N2_3R.restrictField_apply le_top, P38.fieldHeightEquiv_apply,
    Lib.N2_3R.asTest_eq le_top]
  have h1 : ∀ z, (Lib.N2_3R.incl U ⊤ φ) z = φ z := fun z => by
    simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]
  simp_rw [h1]

/-- All integer shifts keep both first carpets. -/
def Good : Set (S10.Wall × PlaneField) :=
  {x | ∀ (s : Side) (j : ℤ),
    (shifted s ((j : ℝ) * commonPeriod) x).trace = (shifted s 0 x).trace}

theorem measurableSet_good (hF : S43.U6_1a) : MeasurableSet Good := by
  have e : Good = ⋂ s : Side, ⋂ j : ℤ,
      {x | (shifted s ((j : ℝ) * commonPeriod) x).trace = (shifted s 0 x).trace} := by
    ext x; simp [Good]
  have : Countable Side := by
    refine Function.Injective.countable (f := fun s : Side => decide (s = .left)) ?_
    intro a b h
    cases a <;> cases b <;> simp_all
  rw [e]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun j =>
    P209.meas_trace_eq (measurable_shifted hF s _) (measurable_shifted hF s 0)

theorem shifted_zero (s : Side) (x : S10.Wall × PlaneField) :
    shifted s 0 x = twoValued (sideWindow x.1 s) (x.1.datum s) (2 * heightGap)
      (2 * heightGap) (restrictField (sideWindow x.1 s) x.2) := by
  have h : P38.fieldHeightEquiv ⊤ 0 x.2 = x.2 := by
    apply Lib.N25_2.fld_ext
    intro φ
    rw [P38.fieldHeightEquiv_apply, zero_mul, add_zero]
  unfold shifted
  rw [h, add_zero]

/-- The carrier has full measure under a law with the prescribed side marginals. -/
theorem good_fibre (hF : S43.U6_1a) {W : S10.Wall} (hW : W.Valid)
    (hp : pole ∉ W.loop.trace) {P : Measure PlaneField}
    (h : ∀ s, P.map (restrictField (sideWindow W s)) =
      gffLaw (sideWindow W s) (fun _ => W.datum s)) :
    ∀ᵐ k ∂P, (W, k) ∈ Good := by
  have hs : ∀ s : Side, ∀ᵐ k ∂P, ∀ j : ℤ,
      (shifted s ((j : ℝ) * commonPeriod) (W, k)).trace = (shifted s 0 (W, k)).trace := by
    intro s
    refine ae_all_iff.2 fun j => ?_
    have hg : 0 < heightGap := by unfold heightGap; positivity
    have h1 := P38.s43_twoValued_heightShift hF (P220.sideWindow_dirichlet hW hp s)
      (W.datum s) (2 * heightGap) (2 * heightGap) ((j : ℝ) * commonPeriod)
      (by positivity) (by positivity) (by linarith)
    rw [← h s] at h1
    filter_upwards [ae_of_ae_map
      (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h1] with k hk
    rw [shifted_zero]
    unfold shifted
    rw [restrict_shift]
    exact hk.1
  filter_upwards [hs .left, hs .right] with k h1 h2 s
  cases s
  · exact h1
  · exact h2

theorem good_window (hF : S43.U6_1a) {Q : Measure WallSample}
    {L : PalmSample → PlaneField} (hL : Measurable L) (hj : JointSideLaws Q L)
    {B : Set S10.Wall} (hB : MeasurableSet B)
    (hfin : wallCampbell Q (Prod.snd ⁻¹' B) < ∞) :
    ∀ᵐ x ∂wallWindow Q B, (x.2, L x) ∈ Good := by
  obtain ⟨K, hK, he, hk⟩ := hj B hB hfin
  have : IsFiniteMeasure (wallWindow Q B) := ⟨by
    rw [wallWindow, Measure.restrict_apply_univ]; exact hfin⟩
  refine ae_of_ae_map (f := fun x : PalmSample => (x.2, L x))
    (measurable_snd.prodMk hL).aemeasurable ?_
  rw [← he]
  refine Measure.ae_compProd_of_ae_ae (measurableSet_good hF) ?_
  filter_upwards [hk] with W hW
  obtain ⟨hv, hp, hW⟩ := hW
  have hl : Measurable (restrictField (sideWindow W .left) : PlaneField → _) :=
    Lib.N2_3R.measurable_restrictField le_top
  have hr : Measurable (restrictField (sideWindow W .right) : PlaneField → _) :=
    Lib.N2_3R.measurable_restrictField le_top
  have hprob := fun s => P202.isProbability_gff
    (P202.admissible_of_dirichlet (P220.sideWindow_dirichlet hv hp s)) (W.datum s)
  have := hprob .left
  have := hprob .right
  refine good_fibre hF hv hp fun s => ?_
  cases s
  · have h := congrArg (Measure.map Prod.fst) hW
    rw [Measure.map_map measurable_fst (hl.prodMk hr), Measure.map_fst_prod,
      measure_univ, one_smul] at h
    exact h
  · have h := congrArg (Measure.map Prod.snd) hW
    rw [Measure.map_map measurable_snd (hl.prodMk hr), Measure.map_snd_prod,
      measure_univ, one_smul] at h
    exact h

/-- Finite windows of walls exhaust the counted walls. -/
theorem good_campbell (hF : S43.U6_1a) {Q : Measure WallSample}
    (hsig : SigmaFinite ((wallCampbell Q).map Prod.snd))
    {L : PalmSample → PlaneField} (hL : Measurable L) (hj : JointSideLaws Q L) :
    ∀ᵐ x ∂wallCampbell Q, (x.2, L x) ∈ Good := by
  let B := spanningSets ((wallCampbell Q).map Prod.snd)
  have hB : ∀ n, MeasurableSet (B n) := measurableSet_spanningSets _
  have h := (ae_restrict_iUnion_iff (μ := wallCampbell Q)
    (fun n => (Prod.snd ⁻¹' B n : Set PalmSample)) (fun x => (x.2, L x) ∈ Good)).2 fun n => by
      refine good_window hF hL hj (hB n) ?_
      rw [← Measure.map_apply measurable_snd (hB n)]
      exact measure_spanningSets_lt_top _ n
  rwa [← preimage_iUnion, iUnion_spanningSets, preimage_univ, Measure.restrict_univ] at h

end CriticalFK.P1109
