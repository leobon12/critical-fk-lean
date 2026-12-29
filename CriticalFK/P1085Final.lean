import CriticalFK.P1085Plan
import CriticalFK.P1168Main
import CriticalFK.P1169Done

/-! The plan P1085 with all its pieces put in. -/

theorem CriticalFK.P1085.Gap3_of
    (h1 : CriticalFK.S44.Q13_chart)
    (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.Q13_transport)
    (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.Q13_trunk)
    (h6 : CriticalFK.S44.Q13_loops)
    (h7 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1024.Gap3 :=
  (@CriticalFK.P1085.Gap3_plan CriticalFK.P1168.Gap1_of (@CriticalFK.P1169.Gap2_of h1 h2 h3 h4 h5 h6 h7))
