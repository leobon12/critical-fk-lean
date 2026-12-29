import CriticalFK.I01StatementsDiagonal

/-! The measurable finite-stage law needed by a raw decorated recoupling. -/
noncomputable section
open MeasureTheory

namespace CriticalFK.P538
open I01

theorem rawStage_measurable {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (j : ℕ) :
    Measurable (rawStage x j) := by
  exact ((hx.1.1.1.2.1 j).2.1).prodMk
    (((hx.2.1 j).1.prodMk (hx.2.1 j).2).prodMk
      (hx.1.2.1.prodMk hx.1.2.2.1))

theorem sameRawStages_restrict {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (r : ℕ → ℕ) :
    SameRawStages x (x.restrict r) r := by
  refine ⟨rfl, fun j => ?_⟩
  exact ⟨rawStage_measurable x hx (r j), rawStage_measurable x hx (r j), rfl⟩

end CriticalFK.P538
