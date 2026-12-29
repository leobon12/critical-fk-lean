import CriticalFK.P2133Plan
import CriticalFK.P2238
import CriticalFK.P2239
import CriticalFK.P2240
import CriticalFK.P2241
import CriticalFK.P2242

/-! The plan P2133 with all its pieces put in. -/

theorem CriticalFK.P2133.Gap7_of :
    CriticalFK.P2051.Gap7 :=
  (@CriticalFK.P2133.Gap7_plan CriticalFK.P2238.Gap1_of CriticalFK.P2239.Gap2_of CriticalFK.P2240.Gap3_of CriticalFK.P2241.Gap4_of CriticalFK.P2242.Gap5_of)
