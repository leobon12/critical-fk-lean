import CriticalFK.P933Plan
import CriticalFK.P980Final
import CriticalFK.P981Final
import CriticalFK.P982
import CriticalFK.P983Final

/-! The plan P933 with all its pieces put in. -/

theorem CriticalFK.P933.Gap7_of
    (h1 : CriticalFK.S44.Q13_fork)
    (h2 : CriticalFK.S44.Q13_transport)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S44.Q13_fresh)
    (h5 : CriticalFK.S44.R_lists) :
    CriticalFK.P474.Gap7 :=
  (@CriticalFK.P933.Gap7_plan h1 h2 h3 CriticalFK.P980.Gap1_of (@CriticalFK.P981.Gap2_of h4) (@CriticalFK.P982.Gap3_of h5) (@CriticalFK.P983.Gap4_of h4))
