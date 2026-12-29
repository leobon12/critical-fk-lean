import CriticalFK.P779Chain
import CriticalFK.P620Plan
import CriticalFK.P779Chart
import CriticalFK.P47Cylinder

/-! P779: measurability in time of the seam moment (`P620.Gap8`), without any hypothesis.
A shape of a loop is a univalent map which fixes zero, or the zero map. The first kind gives
charts of the punctured disk; for the second kind the pulled back field is one junk field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P779
open S08

/-- Field of the inside, at time `p.1`. -/
def inside (p : ℝ × S01.ShapeSample × ChainShape) : S49.PField :=
  chg 2 S49.pWin (S49.seamChart p.1 p.2.2) (S01.chargedCylinder 2 (S01.criticalCylinderField p.2.1))

/-- **The field of the inside is jointly measurable**, up to a null set. -/
theorem aemeasurable_inside (ν : Measure ST3.LoopCollection) :
    AEMeasurable inside ((volume : Measure ℝ).prod (palmShapeInput ν)) := by
  haveI : IsFiniteMeasure (palmShapeInput ν) := by unfold palmShapeInput; infer_instance
  haveI : LocallyCompactSpace OpenDisk := isOpen_ball.locallyCompactSpace
  set P := (volume : Measure ℝ).prod (palmShapeInput ν) with hP
  have mZ : MeasurableSet {p : ℝ × S01.ShapeSample × ChainShape | p.2.2.1 = 0} :=
    measurable_snd.snd.fst (measurableSet_singleton (0 : InteriorMap))
  have h1 : ∀ᵐ x ∂palmShapeInput ν, Coming x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_coming ν)
  have h2 : ∀ᵐ p ∂P, Coming p.2.2 := Measure.quasiMeasurePreserving_snd.ae h1
  have hh : Measurable fun p : ℝ × S01.ShapeSample × ChainShape =>
      S01.chargedCylinder 2 (S01.criticalCylinderField p.2.1) :=
    ((P47.measurable_chargedCylinder 2).comp
      (P47.measurable_criticalCylinderField P47.measurable_lateralCritical)).comp measurable_snd.fst
  rw [← Measure.restrict_univ (μ := P), ← union_compl_self {p | p.2.2.1 = 0}, aemeasurable_union_iff]
  constructor
  · refine (measurable_const (a := chg 2 S49.pWin (S49.seamChart 0 ((0 : InteriorMap), (0 : ℝ), (0 : ℝ)))
      (0 : S49.CField))).aemeasurable.congr ?_
    filter_upwards [ae_restrict_mem mZ] with p hp
    exact zero_field rfl hp _ _ _ _
  · refine S05M6.aemeasurable_chg 2 hh.aemeasurable ?_ fun z _ => (measurable_seamChart z).aemeasurable
    filter_upwards [ae_restrict_mem mZ.compl, ae_restrict_of_ae h2] with p hp hc
    exact (coming_cases hc).resolve_left hp p.1

theorem aemeasurable_seamLen (ν : Measure ST3.LoopCollection) :
    AEMeasurable (fun p : ℝ × S01.ShapeSample × ChainShape => S49.seamLen p.1 p.2)
      ((volume : Measure ℝ).prod (palmShapeInput ν)) :=
  (((Measure.measurable_coe MeasurableSet.univ).comp
    P601.measurable_circleLen).comp_aemeasurable (aemeasurable_inside ν)).ennreal_toReal

/-- **`P620.Gap8`**: the seam moments are a.e. measurable functions of the time. -/
theorem Gap8_of : P620.Gap8 := by
  intro p _
  haveI : IsFiniteMeasure (palmShapeInput S49.whole) := by unfold palmShapeInput; infer_instance
  exact (((aemeasurable_seamLen S49.whole).pow_const p).ennreal_ofReal).lintegral_prod_right'

end CriticalFK.P779
