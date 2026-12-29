import CriticalFK.P553Atoms
import CriticalFK.P876Install

/-! P875: from the corrected chain back to the constants of I01. The only hypothesis is that
`I01.MosaicPiece.inputs` has the corrected value. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P875
open I01

/-- The corrected reader is in place. -/
def Installed : Prop := ∀ (x : PalmSample) (p : MosaicPiece x), P876.pieceInputs p = p.inputs

theorem inputs_installed {x : PalmSample} (p : MosaicPiece x) :
    (match p.request with
      | .bridge _ _ => (P876.installedInputs p).map fun l => l.map fun a => (a.1, 0)
      | _ => P876.installedInputs p) = P876.installedInputs p := by
  rw [P876.installedInputs_eq]
  unfold P876.pieceInputs
  cases p.request <;> simp [Function.comp_def]

variable (hI : Installed)
include hI

theorem interface_installed : P876.interface = chartInterface := by
  funext x P h m q
  unfold P876.interface chartInterface
  cases (finiteMosaicPieces x P h m)[q.1]? with
  | none => rfl
  | some z => simp only [hI x z]

theorem code_installed : P876.codeOf = finiteChartCode := by
  funext x P h m g
  unfold P876.codeOf finiteChartCode P876.rowsOf transportRows
  rw [interface_installed hI]

theorem realized_installed (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    P876.Realized c x P m = c.Realized x P m := by
  unfold P876.Realized FiniteChartCode.Realized
  rw [code_installed hI]

theorem value_installed : P876.rowValue = slotRowValue := by
  funext k x P m q
  cases q <;> simp only [P876.rowValue, slotRowValue, chartTransport, interface_installed hI]

theorem compiles_installed (c : FiniteChartCode) (q : SlotRowQuery) :
    P876.RowCompiles c q = RowCompiles c q := by
  funext e
  unfold P876.RowCompiles RowCompiles
  simp only [realized_installed hI, value_installed hI]

theorem program_installed (c : FiniteChartCode) : P876.program c = compiledProgram c := by
  have : P876.row c = compiledRow c := by
    funext q
    unfold P876.row compiledRow
    simp only [compiles_installed hI]
  unfold P876.program
  rw [this]
  rfl

theorem compilable_installed (c : FiniteChartCode) : P876.Compilable c = c.Compilable := by
  unfold P876.Compilable FiniteChartCode.Compilable FiniteChartCode.Independent
  simp only [realized_installed hI, compiles_installed hI]

/-- The law of I01 keeps absorbing charts only, so it is smaller. -/
theorem law_installed {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (buffers : S12.PrivateBuffers B ST1.Sphere) (k : ℕ) :
    compiledChartLaw p buffers k ≤ P876.law p buffers k := by
  unfold P876.law compiledChartLaw limitChartMeasure stableChartEvent finiteChartEvent
  simp only [compilable_installed hI, realized_installed hI]
  split_ifs with h
  · exact Measure.restrict_mono_set _ fun z hz => hz.2
  · exact le_rfl

/-- The corrected families are the families of P553 as soon as the reader is installed. -/
theorem generation_installed (family : Fin 4) (h : P876.Generation_repaired family) :
    ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω)
      B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
      IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
        ∀ k, ∀ᵐ _z ∂compiledChartLaw p buffers k,
          ∀ i : Fin (chartIndex k).1.key.schema.first.length,
            P553.coordinateFamily ((chartIndex k).1.key.schema.first[i]) = family →
            Pi.single i (1 : ℤ) ∈
              Submodule.span ℤ (P553.boundedPatchVectors (chartIndex k).1 β) := by
  intro Ω _ p B buffers hb hp
  obtain ⟨β, hβ⟩ := h Ω p B buffers hb hp
  refine ⟨β, fun k => ?_⟩
  have he : P553.boundedPatchVectors (chartIndex k).1 β =
      P876.patchVectors (chartIndex k).1 β := by
    unfold P553.boundedPatchVectors P876.patchVectors
    rw [program_installed hI]
  rw [he]
  exact ae_mono (law_installed hI p buffers k) (hβ k)

#print axioms inputs_installed
#print axioms generation_installed

end CriticalFK.P875
