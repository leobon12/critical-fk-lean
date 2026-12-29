import CriticalFK.P1630Plan
import CriticalFK.P1682Closed
import CriticalFK.P1683
import CriticalFK.P1684Final
import CriticalFK.P1685
import CriticalFK.P1686
import CriticalFK.P1687
import CriticalFK.P1688
import CriticalFK.P1689

/-! U7.11a (the free integers of a chart have positive mass on every block of units): the plan of P1630, whose eight pieces are proved. -/
theorem CriticalFK.P1630.U7_11a_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) : CriticalFK.I01.U7_11a :=
  CriticalFK.P1630.U7_11a_plan (@CriticalFK.P1682.Gap1_of h1 h2) (@CriticalFK.P1683.Gap2_of h1 h2) (@CriticalFK.P1684.Gap3_of h1 h2) CriticalFK.P1685.Gap4_of (@CriticalFK.P1686.Gap5_of h1 h2) (@CriticalFK.P1687.Gap6_of h1 h2) (@CriticalFK.P1688.Gap7_of h1 h2) (@CriticalFK.P1689.Gap8_of h1 h2) h1 h2
#print axioms CriticalFK.P1630.U7_11a_of
