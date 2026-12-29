import CriticalFK.P474GeneralCharts

/-! Inverse component charts at arbitrary points, including the zero fallback. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05

theorem inverseChart_zero (z : ℂ) : inverseChart (fun _ => 0) z = 0 := by
  apply dite_eq_right
  rintro ⟨a, ha, hu⟩
  have h0 : (0 : ℂ) ∈ IGBlueprint.D := Metric.mem_ball_self one_pos
  have hh : (1 / 2 : ℂ) ∈ IGBlueprint.D := by
    change (1 / 2 : ℂ) ∈ Metric.ball 0 1
    rw [mem_ball_zero_iff]; norm_num
  have he := (hu 0 ⟨h0, ha.2⟩).trans (hu (1 / 2) ⟨hh, ha.2⟩).symm
  norm_num at he

namespace RegionSamples
variable {X : Type} [MeasurableSpace X] (V : RegionSamples X)

theorem inverse_eq_zero (x : X) {z : ℂ} (hz : z ∉ points (V.region x)) :
    inverseChart (componentChart (points (V.region x))) z = 0 := by
  apply dite_eq_right
  rintro ⟨a, ha, -⟩
  exact hz (ha.2 ▸ (V.chart x).bij.mapsTo ha.1)

theorem inverse_meas_all {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => inverseChart (componentChart (points (V.region x))) (Z x) := by
  classical
  have hs : MeasurableSet {x | Z x ∈ points (V.region x)} :=
    (V.meas.prodMk hZ) MoT.S05M2.meas_mem
  have hm : Measurable fun x => if Z x ∈ points (V.region x) then
      MoT.S05M2.rinv (V.region x) (V.probe x) (Z x) else (0 : ℂ) :=
    Measurable.ite hs (MoT.S05M2.measurable_rinv.comp
      (V.meas.prodMk (V.probe_meas.prodMk hZ))) measurable_const
  convert hm using 1
  funext x
  split_ifs with hx
  · exact V.inverse_eq x hx
  · exact V.inverse_eq_zero x hx

end RegionSamples

namespace ComponentSamples
variable {X : Type} [MeasurableSpace X] (V : ComponentSamples X)

theorem inverse_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => inverseChart (componentChart (points (V.region x))) (Z x) := by
  have hp := V.regularRegions.inverse_meas_all (hZ.comp measurable_subtype_coe)
  have hn : Measurable fun x : {x | ¬ V.regular x} =>
      inverseChart (componentChart (points (V.region x))) (Z x) := by
    convert (measurable_const (a := (0 : ℂ))) using 1
    funext x
    rw [V.chart_zero x.property, inverseChart_zero]
  exact measurable_of_restrict_of_restrict_compl V.regular_meas hp hn

end ComponentSamples
end CriticalFK.P474
