import CriticalFK.P1063
import CriticalFK.P1064Final
import CriticalFK.P1065Final
import CriticalFK.P1066
import CriticalFK.P1225Final

/-! The plan P1018 with all its pieces put in. -/

theorem CriticalFK.P1018.Gap16_of
    (h1 : CriticalFK.S44.Q13_chart)
    (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.Q13_transport)
    (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.Q13_trunk)
    (h6 : CriticalFK.S44.Q13_loops)
    (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P801.Gap16 :=
  (@CriticalFK.P1066.Gap16_of_gaps CriticalFK.P1063.Gap1_of (@CriticalFK.P1064.Gap2_of h1 h2 h3 h4 h5 h6 h7) CriticalFK.P1065.Gap3_of (@CriticalFK.P1225.Gap5_of h8 h1 h2 h3 h4 h5 h6 h7))
