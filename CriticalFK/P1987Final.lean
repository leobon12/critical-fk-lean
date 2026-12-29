import CriticalFK.P1987Plan
import CriticalFK.P2088
import CriticalFK.P2089
import CriticalFK.P2090
import CriticalFK.P2091
import CriticalFK.P2092
import CriticalFK.P2093
import CriticalFK.P2094
import CriticalFK.P2095Marks

/-! The plan P1987 with all its pieces put in. -/

theorem CriticalFK.P1987.Gap7_of :
    CriticalFK.P1893.Gap7 :=
  (@CriticalFK.P1987.Gap7_plan CriticalFK.P2088.Gap1_of CriticalFK.P2089.Gap2_of CriticalFK.P2090.Gap3_of CriticalFK.P2091.Gap4_of CriticalFK.P2092.Gap5_of CriticalFK.P2093.Gap6_of CriticalFK.P2094.Gap7_of CriticalFK.P2095.Gap8_of)
