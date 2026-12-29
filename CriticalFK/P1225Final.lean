import CriticalFK.P1225Plan
import CriticalFK.P1245
import CriticalFK.P1246Final
import CriticalFK.P1247Final
import CriticalFK.P1248

/-! The plan P1225 with all its pieces put in. -/

theorem CriticalFK.P1225.Gap5_of
    (h1 : CriticalFK.S43.U6_1a_signs)
    (h2 : CriticalFK.S44.Q13_chart)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q13_transport)
    (h5 : CriticalFK.S44.CritMap_exists)
    (h6 : CriticalFK.S44.Q13_trunk)
    (h7 : CriticalFK.S44.Q13_loops)
    (h8 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1018.Gap5 :=
  (@CriticalFK.P1225.Gap5_plan CriticalFK.P1245.Gap1_of CriticalFK.P1246.Gap2_of (@CriticalFK.P1247.Gap3_of h1 h2 h3 h4 h5 h6 h7 h8) CriticalFK.P1248.Gap4_of)
