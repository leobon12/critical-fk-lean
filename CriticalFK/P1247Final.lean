import CriticalFK.P1247Plan
import CriticalFK.P1346
import CriticalFK.P1347
import CriticalFK.P1348
import CriticalFK.P1349

/-! The plan P1247 with all its pieces put in. -/

theorem CriticalFK.P1247.Gap3_of
    (h1 : CriticalFK.S43.U6_1a_signs)
    (h2 : CriticalFK.S44.Q13_chart)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q13_transport)
    (h5 : CriticalFK.S44.CritMap_exists)
    (h6 : CriticalFK.S44.Q13_trunk)
    (h7 : CriticalFK.S44.Q13_loops)
    (h8 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1225.Gap3 :=
  (@CriticalFK.P1247.Gap3_plan h1 h2 h3 h4 h5 h6 h7 h8 CriticalFK.P1346.Gap1_of CriticalFK.P1347.Gap2_of CriticalFK.P1348.Gap3_of CriticalFK.P1349.Gap4_of)
