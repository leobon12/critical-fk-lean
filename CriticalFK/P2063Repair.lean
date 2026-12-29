import CriticalFK.P2063Plan
import CriticalFK.P2062Run

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P2011 S48 P2062

/-- Balanced slices do not read the marks of the finite map. -/
theorem sliced_remark {ε P : ℝ} {z : PalmSample} (m : P1704.Marks z) (h : P1311.SlicedUpTo ε P z) : P1311.SlicedUpTo ε P (P1704.remark z m) := by
  obtain ⟨ε', h1, h2, h3⟩ := h
  refine ⟨ε', h1, h2, fun o ho => ?_⟩
  have h4 := h3 o ho
  cases o with
  | none => exact h4
  | some A =>
    intro e he side runs hs lo hi hl hh
    exact h4 e (Eq.mp (congrArg (e ∈ ·) (P1704.requestTrace_eq z m A)) he) side runs hs lo hi hl hh

/-- `Gap1` as soon as the event stands in `Run`. -/
theorem Gap1_repaired (H : ∀ {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}
    (S : Coupled Φ q), ∀ ε > 0, ∀ᶠ j in atTop, P1311.SlicedUpTo ε (S.P j) (S.x j)) : Gap1 := by
  intro Ω Z _ _ _ _ T Φ _ _
  exact .of_forall fun q S red => slices_of S (H S) red
end CriticalFK.P2063
#print axioms CriticalFK.P2063.sliced_remark
#print axioms CriticalFK.P2063.Gap1_repaired
