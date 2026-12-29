import CriticalFK.P48RegularMap
import CriticalFK.P48FamilyJets

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

local instance (m : ℕ) : MeasurableSpace (ℂ [×m]→L[ℝ] ℂ) := borel _
local instance (m : ℕ) : BorelSpace (ℂ [×m]→L[ℝ] ℂ) := ⟨rfl⟩

theorem smoothDiffeomorphism_eval_measurable (x : Sphere) :
    Measurable (fun f : SmoothDiffeomorphism => f.val x) := by
  apply measurable_iff_comap_le.mpr
  exact (le_iSup (fun y : Sphere => MeasurableSpace.comap
    (fun f : SmoothDiffeomorphism => f.val y) (borel Sphere)) x).trans le_sup_left

theorem smoothDiffeomorphism_jet_measurable (b i j : Bool) (m : ℕ) (z : ℂ) :
    Measurable (fun f : SmoothDiffeomorphism => iteratedFDeriv ℝ m
      (chartRead (if b then f.val.symm else f.val) i j) z) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap _ (borel _) ≤ _
  apply le_sup_of_le_right
  apply le_iSup_of_le b
  apply le_iSup_of_le i
  apply le_iSup_of_le j
  apply le_iSup_of_le m
  exact le_iSup (fun w : ℂ => MeasurableSpace.comap
    (fun f : SmoothDiffeomorphism => iteratedFDeriv ℝ m
      (chartRead (if b then f.val.symm else f.val) i j) w) (borel (ℂ [×m]→L[ℝ] ℂ))) z

theorem chartCoordinate_measurable (i : Bool) : Measurable (chartCoordinate i) := by
  apply measurable_of_continuousOn_compl_singleton (chartPole i)
  intro x hx
  exact (chartCoordinate_continuousAt i hx).continuousWithinAt

theorem smoothDiffeomorphism_fderiv_measurable (i j : Bool) (z : ℂ) :
    Measurable (fun f : SmoothDiffeomorphism => fderiv ℝ (chartRead f.val i j) z) := by
  have h := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).continuous.measurable.comp
    (smoothDiffeomorphism_jet_measurable false i j 1 z)
  simpa only [Function.comp_def, Bool.false_eq_true, ite_false, firstJet_eq] using h

theorem smoothDiffeomorphism_jacobian_measurable (x : Sphere) :
    Measurable (fun f : SmoothDiffeomorphism => roundJacobian f.val x) := by
  classical
  let i := chartIndex x
  let z := chartCoordinate i x
  have hread (j : Bool) : Measurable (fun f : SmoothDiffeomorphism => chartRead f.val i j z) :=
    (chartCoordinate_measurable j).comp (smoothDiffeomorphism_eval_measurable (chartPoint i z))
  have hJ (j : Bool) : Measurable (fun f : SmoothDiffeomorphism =>
      ground (chartRead f.val i j z) / ground z *
        (fderiv ℝ (chartRead f.val i j) z).toLinearMap.det) :=
    ((ground_continuous.measurable.comp (hread j)).div_const _).mul
      (ContinuousLinearMap.continuous_det.measurable.comp (smoothDiffeomorphism_fderiv_measurable i j z))
  have hs : MeasurableSet {f : SmoothDiffeomorphism | f.val x = pole} :=
    (smoothDiffeomorphism_eval_measurable x) (measurableSet_singleton pole)
  have hm : Measurable (fun f : SmoothDiffeomorphism => if f.val x = pole then
      ground (chartRead f.val i true z) / ground z *
        (fderiv ℝ (chartRead f.val i true) z).toLinearMap.det else
      ground (chartRead f.val i false z) / ground z *
        (fderiv ℝ (chartRead f.val i false) z).toLinearMap.det) :=
    (hJ true).ite hs (hJ false)
  convert hm using 1
  funext f
  by_cases h : f.val x = pole <;> simp [roundJacobian, chartIndex, h, i, z]

theorem scalarPullback_regular_measurable (r : Sphere → ℝ) (hr : Continuous r) :
    Measurable (fun f : SmoothDiffeomorphism => scalarPullback f.val (sphereRegular r)) := by
  have hm := sphereRegular_measurable_family (fun f : SmoothDiffeomorphism => r ∘ f.val)
    (fun f => hr.comp f.val.continuous)
    (fun x => hr.measurable.comp (smoothDiffeomorphism_eval_measurable x))
  simpa only [scalarPullback_regular _ (Subtype.property _) hr] using hm

theorem charge_measurable : Measurable (fun p : ℝ × SmoothDiffeomorphism =>
    sphereRegular (fun x => p.1 / 2 * Real.log (roundJacobian p.2.val x))) := by
  apply sphereRegular_measurable_family
  · intro p
    exact continuous_const.mul ((roundJacobian_smooth p.2.property.1).1.log
      (fun x => ne_of_gt (p.2.property.2.2 x)))
  · intro x
    exact (measurable_fst.div_const 2).mul
      (((smoothDiffeomorphism_jacobian_measurable x).comp measurable_snd).log)

end CriticalFK.P48
