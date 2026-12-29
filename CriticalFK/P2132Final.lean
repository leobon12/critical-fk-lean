import CriticalFK.P2132Plan
import CriticalFK.P2224
import CriticalFK.P2225
import CriticalFK.P2226
import CriticalFK.P2227
import CriticalFK.P2228

/-! The plan P2132 with all its pieces put in. -/

theorem CriticalFK.P2132.Gap6_of :
    CriticalFK.P2051.Gap6 :=
  (@CriticalFK.P2132.Gap6_plan CriticalFK.P2224.Gap1_of CriticalFK.P2225.Gap2_of CriticalFK.P2226.Gap3_of CriticalFK.P2227.Gap4_of CriticalFK.P2228.Gap5_of)
