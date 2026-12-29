import CriticalFK.P2051Plan
import CriticalFK.P2127Close
import CriticalFK.P2128
import CriticalFK.P2129Last
import CriticalFK.P2130
import CriticalFK.P2131
import CriticalFK.P2132Final
import CriticalFK.P2133Final
import CriticalFK.P2134

/-! The plan P2051 with all its pieces put in. -/

theorem CriticalFK.P2051.Gap7_of :
    CriticalFK.P1856.Gap7 :=
  (@CriticalFK.P2051.Gap7_plan CriticalFK.P2127.Gap1_of CriticalFK.P2128.Gap2_of CriticalFK.P2129.Gap3_of CriticalFK.P2130.Gap4_of CriticalFK.P2131.Gap5_of CriticalFK.P2132.Gap6_of CriticalFK.P2133.Gap7_of CriticalFK.P2134.Gap8_of)
