import CriticalFK.I01DefsCompletion
import CriticalFK.F07

/-! An integer shift of the nuisance discrepancies which leaves every block row unchanged:
the remote columns are absorbed by one translation of the first coordinates. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1299
open I01

/-- The chunks which belong to no block. -/
abbrev Nuis (c : FiniteChartCode) := {i : Fin c.key.schema.chunks // ¬ c.chunkRetained i}

theorem nuis_remote (c : FiniteChartCode) (i : Nuis c) (b : Fin c.blocks) :
    i.1 ∉ c.localChunks b := fun h =>
  i.2 ⟨b, by simpa [compiledLayout] using h⟩

/-- One translation vector for each nuisance chunk. -/
theorem column_absorbed (c : FiniteChartCode) (hc : c.Separable) (i : Nuis c) :
    ∃ t : F07.IntVec c.key.schema.first.length, ∀ b,
      (compiledProgram c).compile.M t b = -(compiledProgram c).compile.column i.1 b := by
  have h : (fun b => -(compiledProgram c).compile.column i.1 b) ∈
      LinearMap.range (compiledProgram c).compile.M := by
    rw [hc.2.1]
    exact fun b _ => neg_mem (hc.2.2.2 b i.1 (nuis_remote c i b))
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun b => congrFun ht b⟩

end CriticalFK.P1299
