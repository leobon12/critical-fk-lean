import CriticalFK.P1752Plan
import CriticalFK.P1891
import CriticalFK.P1892
import CriticalFK.P1893Final
import CriticalFK.K15Closings

/-! P1752 closed: the twins of the repaired surgery (P1893) are the twins of `P1752.TwinsExist`, since the installed good event is the one of reader H22. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01 P1299 P1402

theorem mapsAt_installed (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) (m : MosaicMarks) :
    H22.mapsAt c P k m = P1300.mapsAt P1300.At.now c P k m := by
  ext x
  exact ⟨fun hx => ⟨⟨hx.1.1, (H22.balanced_iff c P x m).2 hx.1.2⟩, hx.2⟩, fun hx => ⟨⟨hx.1.1, (H22.balanced_iff c P x m).1 hx.1.2⟩, hx.2⟩⟩

theorem proper_installed (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) :
    H22.proper c bound P k = proper c bound P k := by
  unfold H22.proper proper H22.types types H22.IsProper
  simp only [mapsAt_installed]

theorem twins_installed (h : H22.TwinsExist) : TwinsExist := by
  intro c hc bound P hP hlim
  have := h c hc bound P hP hlim
  simp only [proper_installed] at this
  exact this

/-- `P1402.Gap2` with all pieces put in. -/
theorem Gap2_closed : CriticalFK.P1402.Gap2 :=
  Gap2_plan CriticalFK.P1891.Gap1_of CriticalFK.P1892.Gap2_of (twins_installed (CriticalFK.P1893.twins_of CriticalFK.P1893.Surgery_of))

#print axioms Gap2_closed

end CriticalFK.P1752
