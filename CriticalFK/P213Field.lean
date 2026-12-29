import CriticalFK.P07StripBasic
import CriticalFK.S10DefsEnergy
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N79_2Collar
import IGBlueprint.Lib.N9_5FinField
import IGBlueprint.Lib.N7_4FinL
import IGBlueprint.Lib.N25_6FinRed
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N21_2PullRestrict

/-! P213: conformal transport of the free field between the strip, the disc and the half-plane. The
first lemmas are those of `P226Marginals`, restated here for windows of this proof. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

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
    (hf : IsConformalBijection f (points V) (points U)) (hU : LQGMetric.ZBAdmissible U) :
    (gffLaw U (fun _ => 0)).map (pullAdd V f (fun _ => 0)) = gffLaw V (fun _ => 0) := by
  have he : N4_1.imgWin V f hf.1 hf.2.injOn = U := TopologicalSpace.Opens.ext hf.2.image_eq
  have hW : LQGMetric.ZBAdmissible (N4_1.imgWin V f hf.1 hf.2.injOn) := he.symm ▸ hU
  have h := image_pullAdd_zero hf.1 hf.2.injOn hW
  rw [← he]
  exact h

theorem lineWord_field : (Word.adjacent (-1) (-1)).field 4 = gffLaw hWin (fun _ => 0) := by
  apply N79_2.gffLaw_congr
  intro z hz
  have h := N9_5Fin.mean_adj 4 (-1) (-1) hz
  simpa [N9_5Fin.two] using h

/-- Pull-back with a constant is pull-back followed by a shift. -/
theorem pullAdd_const {U V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points V) (points U)) (b : ℝ)
    (h : Fld U) : pullAdd V f (fun _ => b) h = shift (pullAdd V f (fun _ => 0) h) b := by
  rw [← N21_2.pullAdd_shift_window hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const h b, shift,
    N27_1.TotalField.pullAdd_add_regular hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const continuousOn_const
      (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet) h]
  simp

/-- The field of constant mean in `U` is the pull-back of the centred field of `V`. -/
theorem map_pullAdd_const {U V : Window} {f : ℂ → ℂ} (hf : IsConformalBijection f (points V) (points U))
    (hU : LQGMetric.ZBAdmissible U) (hV : Greenian V) (b : ℝ) :
    (gffLaw U (fun _ => 0)).map (pullAdd V f (fun _ => b)) = gffLaw V (fun _ => b) := by
  have h1 : (pullAdd V f (fun _ => b) : Fld U → Fld V) = (fun h => shift h b) ∘ pullAdd V f (fun _ => 0) :=
    funext fun h => pullAdd_const hf b h
  have hs : Measurable fun h : Fld V => shift h b :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  rw [h1, ← Measure.map_map hs
    (measurable_pullAdd hf.1 hf.2.injOn hf.2.mapsTo continuousOn_const), map_pullAdd_zero hf hU,
    N29_8Prop.gffLaw_shift hV continuousOn_const]
  simp

end CriticalFK.P213
