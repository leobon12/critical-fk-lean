import CriticalFK.P906Sides
import CriticalFK.P906Loops

/-! Preservation of decoration occurrences in the closed cut charts. -/
namespace CriticalFK.P906

theorem Gap5_of : CriticalFK.P622.Gap5 :=
  Gap5_plan chartLoops_of sidePredicates_of composition_of

#print axioms Gap5_of
end CriticalFK.P906
