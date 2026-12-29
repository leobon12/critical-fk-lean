import CriticalFK.P1986Large
import CriticalFK.P1986Tops
import CriticalFK.P1986Seen
import CriticalFK.P1893Plan

/-! P1986. **The marked readings settle near a typical scale** (`P1893.Gap6`). -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales}

theorem Run.firm (H : Run c Q M X s) : Firm c Q M X where
  scale := H.scale
  draft j := ⟨H.one j, H.draft j⟩
  alike := H.kind
  tame _ hn _ hy := tame_all H hn hy
  large _ hn _ _ ht hu htu σ := large_all H hn ht hu (htu 0) σ
  source _ hn hf := source_all H hn hf
  tops _ hn _ _ σ ht hu := tops_all H hn σ ht hu

theorem Gap6_of : P1893.Gap6 := by
  intro c hc bound P h1 hP
  refine ⟨fun _ _ => True, ?_, fun s hs J M X hA hK => ?_⟩
  · simp [Usual]
  · exact Run.firm (s := s) ⟨hc, hP.comp hA.late, fun j => h1 _, fun j => (hA.good j).2.1, hK, fun j => (hA.good j).2.2.1.2, hs, hA.near⟩

end CriticalFK.P1986

#print axioms CriticalFK.P1986.Gap6_of
