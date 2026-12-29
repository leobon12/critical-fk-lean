import CriticalFK.P2052Plan
import CriticalFK.P2128
import CriticalFK.P2132Final
import CriticalFK.P2133Final
import CriticalFK.P2244
import CriticalFK.P2245
import CriticalFK.P2246Final
import CriticalFK.P2247
import CriticalFK.P2267

/-! The plan P2052 with all its pieces put in. -/

theorem CriticalFK.P2052.Gap8R_of :
    CriticalFK.P2052.Gap8R :=
  (@CriticalFK.P2052.Gap8R_plan CriticalFK.P2244.Gap1_of CriticalFK.P2245.Gap2_of CriticalFK.P2246.Gap3_of CriticalFK.P2247.Gap4_of CriticalFK.P2267.Gap5_of CriticalFK.P2128.Gap2_of CriticalFK.P2132.Gap6_of CriticalFK.P2133.Gap7_of)
