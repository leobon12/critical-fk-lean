import CriticalFK.P2185Plan
import CriticalFK.P2229
import CriticalFK.P2230
import CriticalFK.P2231
import CriticalFK.P2232
import CriticalFK.P2233
import CriticalFK.P2234
import CriticalFK.P2235
import CriticalFK.P2236

/-! The plan P2185 with all its pieces put in. -/

theorem CriticalFK.P2185.Gap2_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P2114.Gap2 :=
  (@CriticalFK.P2185.Gap2_plan h1 h2 CriticalFK.P2229.Gap1_of CriticalFK.P2230.Gap2_of (@CriticalFK.P2231.Gap3_of h1 h2) (@CriticalFK.P2232.Gap4_of h1 h2) (@CriticalFK.P2233.Gap5_of h1 h2) (@CriticalFK.P2234.Gap6_of h1 h2) (@CriticalFK.P2235.Gap7_of h1 h2) (@CriticalFK.P2236.Gap8_of h1 h2))
