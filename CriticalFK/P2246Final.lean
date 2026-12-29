import CriticalFK.P2246Plan
import CriticalFK.P2276
import CriticalFK.P2277
import CriticalFK.P2278
import CriticalFK.P2279
import CriticalFK.P2280
import CriticalFK.P2281
import CriticalFK.P2282

/-! The plan P2246 with all its pieces put in. -/

theorem CriticalFK.P2246.Gap3_of :
    CriticalFK.P2052.Gap3 :=
  (@CriticalFK.P2246.Gap3_plan CriticalFK.P2276.Gap1_of CriticalFK.P2277.Gap2_of CriticalFK.P2278.Gap3_of CriticalFK.P2279.Gap4_of CriticalFK.P2280.Gap5_of CriticalFK.P2281.Gap6_of CriticalFK.P2282.Gap7_of)
