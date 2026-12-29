import CriticalFK.P1630Plan
import CriticalFK.P1682Closed
import CriticalFK.P1683
import CriticalFK.P1684Final
import CriticalFK.P1685
import CriticalFK.P1686
import CriticalFK.P1687
import CriticalFK.P1688
import CriticalFK.P1689

/-! The plan P1630 with all its pieces put in. -/

theorem CriticalFK.P1630.Gap3_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P596.Gap3 :=
  (@CriticalFK.P1630.Gap3_plan (@CriticalFK.P1682.Gap1_of h1 h2) (@CriticalFK.P1683.Gap2_of h1 h2) (@CriticalFK.P1684.Gap3_of h1 h2) CriticalFK.P1685.Gap4_of (@CriticalFK.P1686.Gap5_of h1 h2) (@CriticalFK.P1687.Gap6_of h1 h2) (@CriticalFK.P1688.Gap7_of h1 h2) (@CriticalFK.P1689.Gap8_of h1 h2) h1 h2)
