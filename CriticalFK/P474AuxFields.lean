import CriticalFK.P474GeneralFields
import IGBlueprint.Lib.N29_2ChartPullback

/-! Joint pullback of the auxiliary free field into a component. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped NNReal ENNReal Classical
namespace CriticalFK.P474
open S05

namespace RegionSamples
variable {X : Type} [MeasurableSpace X] (V : RegionSamples X)

theorem pullAux_meas {J : X → Fld dWin} (hJ : Measurable J) :
    Measurable fun x => pullAdd dWin (componentChart (points (V.region x)))
      (fun _ => 0) (J x) := by
  have hb : points dWin = IGBlueprint.D := Metric.isOpen_ball.interior_eq
  have hc (x : X) : Conf (componentChart (points (V.region x))) dWin dWin := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hb]; exact (V.chart x).diff
    · rw [hb]; exact (V.chart x).bij.injOn
    · rw [hb]; exact fun z hz => V.sub x ((V.chart x).bij.mapsTo hz)
  have hm := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily
    (fun x => componentChart (points (V.region x))) (fun _ _ => (0 : ℝ))
    (fun x => (hc x).1) (fun x => (hc x).inj) (fun x => (hc x).maps)
    (fun z hz => V.chart_meas measurable_const (fun _ => by
      have hz' : ‖z‖ < 1 := by simpa [hb, IGBlueprint.D, Metric.mem_ball, dist_zero_right] using hz
      exact hz'.le))
    (fun _ => continuous_const.continuousOn) (fun _ _ => measurable_const)
  exact hm.comp (hJ.prodMk measurable_id)

end RegionSamples

namespace ComponentSamples
variable {X : Type} [MeasurableSpace X] (V : ComponentSamples X)

theorem pullAux_meas {J : X → Fld dWin} (hJ : Measurable J) :
    Measurable fun x => pullAdd dWin (componentChart (points (V.region x)))
      (fun _ => 0) (J x) := by
  have hp := V.regularRegions.pullAux_meas (hJ.comp measurable_subtype_coe)
  have hn : Measurable fun x : {x | ¬ V.regular x} =>
      pullAdd dWin (componentChart (points (V.region x))) (fun _ => 0) (J x) := by
    convert (measurable_const (a := Classical.epsilon (fun _ : Fld dWin => False))) using 1
    funext x
    rw [V.chart_zero x.property]
    exact pullAdd_const ⟨0, by
      change 0 ∈ interior (Metric.ball (0 : ℂ) 1)
      rw [Metric.isOpen_ball.interior_eq]
      exact Metric.mem_ball_self one_pos⟩ _ _ _
  exact measurable_of_restrict_of_restrict_compl V.regular_meas hp hn

end ComponentSamples
end CriticalFK.P474
