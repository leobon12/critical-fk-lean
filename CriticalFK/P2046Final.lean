import CriticalFK.P2046Plan
import CriticalFK.P2138
import CriticalFK.P2139
import CriticalFK.P2140
import CriticalFK.P2141
import CriticalFK.P2142
import CriticalFK.P2143
import CriticalFK.P2144

/-! The plan P2046 with all its pieces put in. -/

theorem CriticalFK.P2046.Gap2_of :
    CriticalFK.P1856.Gap2 :=
  (@CriticalFK.P2046.Gap2_plan CriticalFK.P2138.Gap1_of CriticalFK.P2139.Gap2_of CriticalFK.P2140.Gap3_of CriticalFK.P2141.Gap4_of CriticalFK.P2142.Gap5_of CriticalFK.P2143.Gap6_of CriticalFK.P2144.Gap7_of)
