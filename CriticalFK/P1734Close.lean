import CriticalFK.P1765
import CriticalFK.P1766
import CriticalFK.P1612
import CriticalFK.P1613
import CriticalFK.P1614Gap3
import CriticalFK.P1615
import CriticalFK.P1616Gap5

/-! The bound with readings on both sides (`P1682.Gap2`): the plan of P1734 with its two pieces and the five pieces of P1158, all proved. -/
theorem CriticalFK.P1734.twoSides_closed : CriticalFK.P1682.Gap2 :=
  CriticalFK.P1734.Gap2_plan CriticalFK.P1765.Gap1_of CriticalFK.P1766.Gap2_of CriticalFK.P1612.Gap1_of CriticalFK.P1613.Gap2_of
    CriticalFK.P1614.Gap3_of CriticalFK.P1615.Gap4_of CriticalFK.P1616.Gap5_of
#print axioms CriticalFK.P1734.twoSides_closed
