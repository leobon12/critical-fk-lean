import CriticalFK.P1691Limit
import CriticalFK.P1691Pair

/-! P1691: **typical limit trees are fine** (`P560.Gap2`): areas of the children add up, perimeters are different, each label which is
present passes to exactly one child, except the target. For the free pair this is read from the limit fans; exact sizes are reached by bounds between the
finite laws. -/
namespace CriticalFK.P1691

/-- **The task.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P560.Gap2 := Gap2_from pairBoth h1 h3

end CriticalFK.P1691
#print axioms CriticalFK.P1691.Gap2_of
#check (CriticalFK.P1691.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P560.Gap2)
