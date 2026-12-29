import CriticalFK.P1102Lift
import CriticalFK.P1102Compatibility

/-! Realization of the signed local total-variation limits by compatible
lists on the countable standard Borel sample space. -/

namespace CriticalFK.P1102

theorem Gap3_of : CriticalFK.P1023.Gap3 :=
  Gap3_of_outline LocalLift_of CompatibleLift_of

#print axioms Gap3_of

end CriticalFK.P1102
