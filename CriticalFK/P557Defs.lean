import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsActualRecords
import CriticalFK.I01StatementsActualFamilies

/-! P557: repaired form of `I01.U8_5_advance_actual` (p. 146) and the array of extractions which it needs.
In `I01.OffsetBarrier` the extraction at each offset is free to use its own law of the embedding, so the bound at the
offset i says nothing which is uniform in i. Here all offsets live over ONE embedded input, as on pp. 145--146. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P557
open CriticalFK.I01

/-- The repaired text stands in I01 since the second round of corrections. -/
abbrev U8_5_advance_array : Prop := I01.U8_5_advance_actual

/-- Record scales, p. 145, for all levels at once: the text of `I01.RawRecordExtraction_repaired`. -/
abbrev RecordArrayExists : Prop := I01.RawRecordExtraction_repaired

/-- Each row of an array of records satisfies the five clauses of `I01.RawRecordExtraction_repaired`. -/
theorem row_of_array {Ω : Type} [MeasurableSpace Ω] {y : ℕ → ℕ → RawSurfaceData Ω} {ε : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (h : IsBarrierArray y ε u) (n : ℕ) :
    IsRawChartExtraction (y n 0) ∧ (∀ j, 0 < u n j) ∧ HasRawELLimits (y n 0) (u n) ∧
      OffsetBarrier (y n 0) (ε n) (u n) := by
  have hf : ∀ i, IsRawChartExtraction (y n i) ∧ ∀ j, 0 < u n j := fun i => by
    have h1 := h.2.1 (Nat.pair n i)
    simp only [Nat.unpair_pair] at h1
    exact ⟨h1.1, fun j => (h1.2.1 0 j).2⟩
  exact ⟨(hf 0).1, (hf 0).2, (h.2.2 n 0).2.1, fun i => ⟨Ω, inferInstance, y n i, (hf i).1, (h.2.2 n i).1,
    (h.2.2 n i).2.2.1⟩⟩

end CriticalFK.P557
