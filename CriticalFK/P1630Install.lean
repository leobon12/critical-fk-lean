import CriticalFK.P875Install
import CriticalFK.P875Counts

noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P1630
open I01

/-- **The corrected reader is installed.** -/
theorem installed : P875.Installed := by
  intro x p
  obtain ⟨q, a, b, z, w, l, i, j⟩ := p
  cases q with
  | bridge _ _ =>
    cases z with
    | none => rfl
    | some z => cases l with
      | nil => rfl
      | cons e l => simp [P876.pieceInputs, MosaicPiece.inputs, Function.comp_def]
  | _ => rfl

theorem program_eq (c : FiniteChartCode) : P876.program c = compiledProgram c := P875.program_installed installed c
theorem compilable_eq (c : FiniteChartCode) : P876.Compilable c = c.Compilable := P875.compilable_installed installed c
theorem realized_eq (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    P876.Realized c x P m = c.Realized x P m := P875.realized_installed installed c x P m

end CriticalFK.P1630
#print axioms CriticalFK.P1630.installed
