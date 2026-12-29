import CriticalFK.P929Plan
import CriticalFK.P970
import CriticalFK.P971Final

/-! The plan P929 with all its pieces put in. -/

theorem CriticalFK.P929.Gap3_of
    (h1 : CriticalFK.S44.Q13_target)
    (h2 : CriticalFK.S44.Q13_transport)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S44.P5_3_mixed) :
    CriticalFK.P474.Gap3 :=
  (@CriticalFK.P929.Gap3_of_plan h1 h2 h3 h4 CriticalFK.P970.Gap1_of CriticalFK.P971.Gap2_of)
