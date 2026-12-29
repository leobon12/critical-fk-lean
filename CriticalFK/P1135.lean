import CriticalFK.P1135Field
import CriticalFK.P1098Plan

/-! P1135: the witness of `P1098.OrdinarySide`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1135
open P25

/-- **The ordinary side.** -/
def side : P1098.OrdinarySide where
  Ω := Om
  standard := by
    have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
    infer_instance
  P := Pr
  probability := inferInstance
  h := hh
  law_h := law_hh
  record := MeasurableSpace.comap Prod.fst inferInstance
  W ω := dm .right ω.1.1
  g ω := g ω.1
  full := full
  sub ω := dm_le _ _
  connected := ae_line (ae_geo.mono fun _ h => h.2.1)
  simply_connected := ae_line (ae_geo.mono fun _ h => h.1)
  mean := by
    have h := ae_mean
    rw [← map_fst] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  ray := ae_line (ae_geo.mono fun _ h => h.2.2)

theorem Gap1_of : P1098.Gap1 := ⟨side⟩

end CriticalFK.P1135
