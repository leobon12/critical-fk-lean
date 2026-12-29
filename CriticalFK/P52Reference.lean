import CriticalFK.S01StatementsLocalLaws
import MoT.S03F1
import MoT.S03S2A
import IGBlueprint.Lib.N25_2Plane

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem measurable_pin {U : Window} (ρ : Test U) : Measurable (pin ρ) :=
  Lib.N25_2.measurable_shiftMap.comp
    (measurable_id.prodMk (LQGMetric.measurable_distOn_apply ρ).neg)

theorem restrict_self {U : Window} (h : Fld U) : restrictField U h = h := by
  ext φ
  rw [MoT.S03F1.restrict_eval le_rfl]
  congr 1
  ext z
  exact MoT.S03F1.asTest_apply le_rfl φ z

theorem wholePlane_probability : IsProbabilityMeasure wholePlaneLaw := by
  unfold wholePlaneLaw
  infer_instance

theorem wholePlane_normalized : LQGMetric.IsNormalizedWPGFF id wholePlaneLaw :=
  (MoT.S03F1.gauss_circ_iff measurable_id).mp
    (MoT.S03F1.isGauss_id.mpr (MoT.S03F1.isGaussField_pin .plane
      MoT.S03F1.circ_pin.1))

theorem wholePlane_free : MoT.S03F1.IsFree ⊤ MoT.S03F1.kerC wholePlaneLaw id :=
  (MoT.S03F1.free_plane_iff measurable_id).mpr wholePlane_normalized.1

theorem wholePlane_restrict_localAC (U : Window) :
    LocalAC U (wholePlaneLaw.map (restrictField U)) := by
  refine ⟨fun _ => U, fun _ => unitTest U, ?_, fun n hU => ?_⟩
  · ext x
    simp only [mem_iUnion]
    exact ⟨fun hx => ⟨0, hx⟩, fun ⟨n, hn⟩ => hn⟩
  have hr := Lib.N2_3R.measurable_restrictField (show U ≤ ⊤ from le_top)
  have hm := (measurable_pin (unitTest U)).comp
    (Lib.N2_3R.measurable_restrictField (show U ≤ U from le_rfl))
  refine ⟨⟨le_rfl, Lib.N25_2Pin.mass_unitTest hU, ?_⟩, hm⟩
  apply Measure.absolutelyContinuous_of_eq
  change (wholePlaneLaw.map (restrictField U)).map
    ((pin (unitTest U)) ∘ restrictField U) =
      wholePlaneLaw.map (fun h => pin (unitTest U) (restrictField U h))
  rw [Measure.map_map hm hr]
  congr 1
  funext h
  exact congrArg (pin (unitTest U)) (restrict_self _)

theorem wholePlane_localAC : LocalAC ⊤ wholePlaneLaw := by
  have he : wholePlaneLaw.map (restrictField ⊤) = wholePlaneLaw := by
    simpa only [show (restrictField ⊤ : PlaneField → PlaneField) = id from
      funext restrict_self] using (Measure.map_id (μ := wholePlaneLaw))
  rw [← he]
  exact wholePlane_restrict_localAC ⊤

theorem criticalChaos_measurable (H : L2_2) (U : Window) :
    Measurable (criticalChaos (U := U)) := by
  letI := wholePlane_probability
  have hr := Lib.N2_3R.measurable_restrictField (show U ≤ ⊤ from le_top)
  have hp : IsProbabilityMeasure (wholePlaneLaw.map (restrictField U)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  exact (H U _ hp (wholePlane_restrict_localAC U)).1.1

theorem conf_translate (a : ℂ) : MoT.ConfOnto (fun z => z + a) ⊤ ⊤ := by
  refine ⟨(differentiable_id.add_const a).differentiableOn, ?_⟩
  exact ⟨fun _ _ => trivial, fun _ _ _ _ h => add_right_cancel h,
    fun z _ => ⟨z - a, trivial, sub_add_cancel _ _⟩⟩

theorem chg_translate (a : ℂ) (h : PlaneField) :
    MoT.chg 2 ⊤ (fun z => z + a) h = MoT.S03F1.comp ⊤ (fun z => z + a) h := by
  have he : MoT.corr 2 (fun z => z + a) = fun _ => 0 := by
    funext z
    simp [MoT.corr]
  unfold MoT.chg MoT.S03F1.comp
  rw [he]

theorem translated_free (a : ℂ) :
    MoT.S03F1.IsFree ⊤ MoT.S03F1.kerC wholePlaneLaw
      (MoT.chg 2 ⊤ (fun z => z + a)) := by
  have H := MoT.S03F1.free_moebius (U := ⊤) (V := ⊤)
    (a := 1) (b := a) (c := 0) (d := 1) (by simp)
    (by intro z hz; simp) (by intro z hz; trivial) wholePlane_free
  change MoT.S03F1.IsFree ⊤ MoT.S03F1.kerC wholePlaneLaw
    (fun h => MoT.chg 2 ⊤ (fun z => z + a) h)
  simp_rw [chg_translate]
  simpa only [one_mul, zero_mul, zero_add, div_one, id_eq] using H

theorem translate_pinned_law (a : ℂ) (ρ : Test (⊤ : Window))
    (hρ : (∫ z, ρ z) = 1) :
    wholePlaneLaw.map (fun h => pin ρ (MoT.chg 2 ⊤ (fun z => z + a) h)) =
      wholePlaneLaw.map (pin ρ) := by
  exact (MoT.S03F1.free_pin_smooth .plane ρ hρ (translated_free a)).map_eq.trans
    (MoT.S03F1.free_pin_smooth .plane ρ hρ wholePlane_free).map_eq.symm

#print axioms translate_pinned_law
#print axioms criticalChaos_measurable
end CriticalFK.P52
