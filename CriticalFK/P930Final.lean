import CriticalFK.P930Plan
import CriticalFK.P972
import CriticalFK.P973
import CriticalFK.P974

/-! The plan P930 with all its pieces put in. -/

theorem CriticalFK.P930.Gap4_of
    (h1 : CriticalFK.S44.Q13_fork)
    (h2 : CriticalFK.S44.Q13_transport)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S44.P5_3_mixed) :
    CriticalFK.P474.Gap4 :=
  (@CriticalFK.P930.Gap4_of_plan h1 h2 h3 h4 CriticalFK.P972.Gap1_of CriticalFK.P973.Gap2_of CriticalFK.P974.Gap3_of)
