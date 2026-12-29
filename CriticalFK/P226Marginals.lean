import CriticalFK.P226Fields
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N7_4RootMarks
import IGBlueprint.Lib.ExtWangWuLevelPath

/-! The half-plane marginal of the field used by the actual S11 branch.
The pullback is measurable and has exactly the adjacent (-1,-1) law.
This verifies the Gaussian-law adapter without imposing a joint Gaussian law.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped Classical

namespace CriticalFK.P226

theorem measurable_pullAdd {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) :
    Measurable (pullAdd (U := U) V f b) := by
  obtain ⟨P, _, hP, _⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  refine N25_2.measurable_fld_iff.2 fun φ => ?_
  simp only [hP]
  exact (N25_2.measurable_eval (P φ)).add_const _

theorem image_pullAdd_zero {V : Window} {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hW : LQGMetric.ZBAdmissible (N4_1.imgWin V f hd hi)) :
    (gffLaw (N4_1.imgWin V f hd hi) (fun _ => 0)).map
      (pullAdd V f (fun _ => 0)) = gffLaw V (fun _ => 0) := by
  have hV := zbAdmissible_of_conf (N4_1.bij_imgWin hd hi) hW
  have hself {W : Window} (h : Fld W) : restrictField W h = h := by
    rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]
  have he : pullAdd (U := N4_1.imgWin V f hd hi) V f (fun _ => 0) =
      distPullback (N4_1.bij_imgWin hd hi) := by
    funext h
    rw [N4_1.pullAdd_eq_pull hd hi le_rfl le_rfl
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz)
      locallyIntegrableOn_zero, N79_2.restrictDist_self, hself]
    simp only [N25_2.regular_zero, add_zero]
  rw [he]
  exact N25_2.map_eq_gffLaw_zero hV
    (isZeroBoundaryGFF_distPullback (N4_1.bij_imgWin hd hi)
      (N25_2.isZeroBoundaryGFF_gffLaw_zero hW))

theorem map_pullAdd_zero {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f (points V) (points U))
    (hU : LQGMetric.ZBAdmissible U) :
    (gffLaw U (fun _ => 0)).map (pullAdd V f (fun _ => 0)) =
      gffLaw V (fun _ => 0) := by
  have he : N4_1.imgWin V f hf.1 hf.2.injOn = U :=
    TopologicalSpace.Opens.ext hf.2.image_eq
  have hW : LQGMetric.ZBAdmissible (N4_1.imgWin V f hf.1 hf.2.injOn) := he.symm ▸ hU
  have h := image_pullAdd_zero hf.1 hf.2.injOn hW
  rw [← he]
  exact h

theorem ordinaryWord_legal : (Word.adjacent (-1) (-1)).legal :=
  ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)

theorem ordinaryWord_field : (Word.adjacent (-1) (-1)).field 4 =
    gffLaw hWin (fun _ => 0) := by
  apply N79_2.gffLaw_congr
  intro z hz
  have h := N9_5Fin.mean_adj 4 (-1) (-1) hz
  simpa [N9_5Fin.two] using h

/-- The chosen physical chart reads the centered ordinary half-plane field. -/
theorem ordinaryPlaneLaw_read {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y)
    {P : Measure PlaneField} (hP : S11.OrdinaryPlaneLaw U 0 P) :
    P.map (fun h => pullAdd hWin (localCoord (S10.chordChart U x y))
      (fun _ => 0) (restrictField U h)) = (Word.adjacent (-1) (-1)).field 4 := by
  have hc := Hydro.isConformalBijection_localCoord (selected_chordChart hU hf).1.1
  have hm := measurable_pullAdd (U := U) (V := hWin)
    hc.1 hc.2.injOn hc.2.mapsTo (continuousOn_const (c := (0 : ℝ)))
  have hR : Measurable (restrictField U : PlaneField → Fld U) :=
    N2_3R.measurable_restrictField le_top
  have he := (Measure.map_map (μ := P) hm hR).symm
  apply he.trans
  rw [hP.2]
  simp only [zero_mul]
  rw [map_pullAdd_zero hc (jordan_greenian hU).2, ordinaryWord_field]

#print axioms map_pullAdd_zero
#print axioms ordinaryPlaneLaw_read

/-- The centered half-plane field used inside the selected physical branch. -/
def halfPlaneRead (U : Window) (x y : Sph) (h : PlaneField) : HField :=
  pullAdd hWin (localCoord (S10.chordChart U x y)) (fun _ => 0) (restrictField U h)

theorem measurable_halfPlaneRead {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) : Measurable (halfPlaneRead U x y) := by
  have hc := Hydro.isConformalBijection_localCoord (selected_chordChart hU hf).1.1
  exact (measurable_pullAdd (U := U) (V := hWin) hc.1 hc.2.injOn
    hc.2.mapsTo continuousOn_const).comp (N2_3R.measurable_restrictField le_top)

/-- The joint curve/field marginal needed by the receiving-bank theorem.
It is the actual graph pair, not just the curve's distribution. -/
theorem ordinaryPlaneLaw_paired {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y)
    {P : Measure PlaneField} (hP : S11.OrdinaryPlaneLaw U 0 P) :
    P.map (fun h => (graphPath 4 (Word.adjacent (-1) (-1)) (halfPlaneRead U x y h),
      halfPlaneRead U x y h)) = paired 4 (Word.adjacent (-1) (-1)) := by
  have hm := (N7_4Fin.meas_graph (by norm_num : (0 : ℝ) < 4)
    ordinaryWord_legal.1).prodMk measurable_id
  apply (Measure.map_map (μ := P) hm (measurable_halfPlaneRead hU hf)).symm.trans
  rw [show P.map (halfPlaneRead U x y) = (Word.adjacent (-1) (-1)).field 4 from
    ordinaryPlaneLaw_read hU hf hP]
  exact N5_2Fin.graph_pair (by norm_num) ordinaryWord_legal.1

theorem ordinaryPlaneLaw_rawGeometry {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y)
    {P : Measure PlaneField} (hP : S11.OrdinaryPlaneLaw U 0 P) :
    ∀ᵐ h ∂P, let p := graphPath 4 (Word.adjacent (-1) (-1)) (halfPlaneRead U x y h)
      p.Simple ∧ halfChord p := by
  have ha := (N7_4Fin.ae_chordal (by norm_num : (0 : ℝ) < 4)
    ordinaryWord_legal.1).1
    (N7_4.ae_simple_halfChord_legal (by norm_num [ordinary]) ordinaryWord_legal)
  rw [← ordinaryPlaneLaw_read hU hf hP] at ha
  exact ae_of_ae_map (measurable_halfPlaneRead hU hf).aemeasurable ha

#print axioms ordinaryPlaneLaw_paired
#print axioms ordinaryPlaneLaw_rawGeometry

end CriticalFK.P226
