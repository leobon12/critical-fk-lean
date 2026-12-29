import CriticalFK.P1833Main
import CriticalFK.P1816Final
import CriticalFK.P1817Final
import CriticalFK.P1868Defs
import CriticalFK.H18Joint

/-! K14: what becomes a projection or closed with the installed clauses. `P1833.Gap8_of: P704.Gap8`, `P1816.Gap1_of: P1758.Gap1` and
`P1817.Gap2_of: P1758.Gap2` stand in `P1833Main`, `P1816Final`, `P1817Final`. -/
namespace CriticalFK.P1868

/-- The exact law of sphere and central loop is the fourth clause of `I01.IsSharedInput`. -/
theorem SharedMixed_of : SharedMixed := fun _ h => h.2.2.2

end CriticalFK.P1868
#print axioms CriticalFK.P1868.SharedMixed_of
#print axioms CriticalFK.P1833.Gap8_of
#print axioms CriticalFK.P1816.Gap1_of
#print axioms CriticalFK.P1817.Gap2_of
