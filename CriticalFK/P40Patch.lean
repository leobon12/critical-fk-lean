import CriticalFK.S01StatementsLocal
import IGBlueprint.Lib.N76_1FinGood
import IGBlueprint.Lib.N76_1FinChart
import IGBlueprint.Lib.N76_1ScalarReadings

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint

namespace CriticalFK.P40

theorem disk_circlePatch (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂S01.diskLaw z r, CirclePatch h (points (S01.diskWindow z r)) :=
  (IGBlueprint.Lib.N76_1Fin.step_chart (S01.diskWindow z r) Metric.isBounded_ball).mono fun _ hh =>
    (IGBlueprint.Lib.N76_1Fin.raw_id hh).patch Subset.rfl

theorem measurable_disk_quantumCircle (z : ℂ) (r : ℝ) :
    Measurable (fun p : Fld (S01.diskWindow z r) × ℂ × ℝ =>
      quantumCircle p.1 p.2.1 p.2.2) :=
  IGBlueprint.Lib.N76_1Readings.measurable_quantumCircle _

theorem disk_rawGood (z : ℂ) (r : ℝ) :
    ∀ᵐ h ∂S01.diskLaw z r, IGBlueprint.Lib.N76_1Fin.RawGood h :=
  (IGBlueprint.Lib.N76_1Fin.step_chart (S01.diskWindow z r) Metric.isBounded_ball).mono fun _ hh =>
    (IGBlueprint.Lib.N76_1Fin.raw_id hh).circleGood.1

end CriticalFK.P40
