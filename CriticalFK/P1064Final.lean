import CriticalFK.P1064Plan
import CriticalFK.P1194Main
import CriticalFK.P1195
import CriticalFK.P1196Final
import CriticalFK.P1197
import CriticalFK.P1198

/-! The plan P1064 with all its pieces put in. -/

theorem CriticalFK.P1064.Gap2_of
    (h1 : CriticalFK.S44.Q13_chart)
    (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.Q13_transport)
    (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.Q13_trunk)
    (h6 : CriticalFK.S44.Q13_loops)
    (h7 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1018.Gap2 :=
  (@CriticalFK.P1064.Gap2_plan h1 h2 CriticalFK.P1194.Gap1_of (@CriticalFK.P1195.Gap2_of h3 h4 h5 h6 h7) CriticalFK.P1196.Gap3_of CriticalFK.P1197.Gap4_of CriticalFK.P1198.Gap5_of)
