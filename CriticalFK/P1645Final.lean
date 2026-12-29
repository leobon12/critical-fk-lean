import CriticalFK.P1645Plan
import CriticalFK.P1674Limit
import CriticalFK.P1675
import CriticalFK.P1676
import CriticalFK.P1677
import CriticalFK.P1678Final
import CriticalFK.P1679
import CriticalFK.P1680
import CriticalFK.P1681

/-! The plan P1645 with all its pieces put in. -/

theorem CriticalFK.P1645.Gap4_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P965.Gap4 :=
  (@CriticalFK.P1645.Gap4_plan h1 h2 (@CriticalFK.P1674.Gap1_of h1 h2) CriticalFK.P1675.Gap2_of CriticalFK.P1676.Gap3_of CriticalFK.P1677.Gap4_of CriticalFK.P1678.Gap5_of (@CriticalFK.P1679.Gap6_of h1 h2) (@CriticalFK.P1680.Gap7_of h1 h2) (@CriticalFK.P1681.Gap8_of h1 h2))
