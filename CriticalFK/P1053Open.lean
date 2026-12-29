import CriticalFK.P1053
import CriticalFK.P719Plan
import CriticalFK.P721Plan
import CriticalFK.P888Plan
import CriticalFK.P892Plan
import CriticalFK.P889Final
import CriticalFK.P890Final
import CriticalFK.P891Final
import CriticalFK.P893Final
import CriticalFK.P1000
import CriticalFK.P1001
import CriticalFK.P1002Plan
import CriticalFK.P1003
import CriticalFK.P1006
import CriticalFK.P1106
import CriticalFK.P1107
import CriticalFK.P1108

/-! P1053: `P615.Gap3` from the only two pieces below P626 which are still open: `P892.GapExposed` (P1047) and
`P892.GapMeasurable` (P1048). The other six pieces of P892 are filled in from proved theorems. -/

set_option autoImplicit false
namespace CriticalFK.P1053
open S49

/-- The laws of one round (`P892.GapRoundLaw` is the same proposition). -/
theorem roundLaw : P719.Gap1 :=
  P888.Gap1_plan P1000.Gap1_of P1001.Gap2_of (P1002.Gap3_plan P1106.Gap1_of P1107.Gap2_of P1108.Gap3_of) P1003.Gap4_of

/-- **`P626.Gap1`**, without hypotheses. -/
theorem inner : P626.Gap1 := P719.Gap1_plan roundLaw P889.Gap2_of P890.Gap3_of P891.Gap4_of

/-- The atlas: only the exposed boundary (P1047) and the measurability (P1048) are open. -/
theorem atlas_from (e : P892.GapExposed) (m : P892.GapMeasurable) : P721.Gap1 :=
  P892.Gap1_plan roundLaw P890.Gap3_of P1007.Gap1_of P1008.Gap2_of P1009.Gap3_of e P1006.GapTransport_of m

theorem contacts_from (e : P892.GapExposed) (m : P892.GapMeasurable) : P626.Gap3 :=
  P721.Gap3_plan (atlas_from e m) P893.Gap2_of

/-- **`P615.Gap3` from the two open pieces** and named steps. -/
theorem Gap3_from_open (e : P892.GapExposed) (m : P892.GapMeasurable)
    (c1 : S41.C1) (c2 : S41.C2) (loops : E2_loops) (reach : E2_reach) (success : E2_success)
    (marks : E1_marks) (limit : E1_loops) (polar : E1_polar)
    (plane : S43.WholePlane) (mobius : S43.WholePlaneMobius) : P615.Gap3 :=
  Gap3_from inner (contacts_from e m) c1 c2 loops reach success marks limit polar plane mobius

end CriticalFK.P1053
#print axioms CriticalFK.P1053.inner
#print axioms CriticalFK.P1053.Gap3_from_open
