import CriticalFK.P42Circle
import CriticalFK.P42Multiplication

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01

/-- Exact shift rules and dependent positive random measure multiplication. -/
theorem U2_1_Shift_of : CriticalFK.S01.U2_1_Shift := by
  refine ⟨fun U h H c φ hφ => pair_shift H c φ hφ,
    fun U γ _ h _ c => qArea_shift γ h c,
    fun U h H F hF K hK hKU => circle_add H hF hK hKU, ?_⟩
  intro Ω _ P hP U N M F G hn hm hg hN hM hw hu
  letI := hP
  exact localWeak_weight (a := id) (b := 2) (tendsto_id.mono_left nhdsWithin_le_nhds)
    hn hm hg hN hM hw hu

#print axioms U2_1_Shift_of
end CriticalFK.P42
