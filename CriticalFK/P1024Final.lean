import CriticalFK.P1024Plan
import CriticalFK.P1083Final
import CriticalFK.P1084Final
import CriticalFK.P1085Final
import CriticalFK.P1086Final

/-! The plan P1024 with all its pieces put in. -/

theorem CriticalFK.P1024.Gap9_of
    (h1 : CriticalFK.S43.U6_1a_signs)
    (h2 : CriticalFK.S44.Q13_chart)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q13_transport)
    (h5 : CriticalFK.S44.CritMap_exists)
    (h6 : CriticalFK.S44.Q13_trunk)
    (h7 : CriticalFK.S44.Q13_loops)
    (h8 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P801.Gap9 :=
  (@CriticalFK.P1024.Gap9_plan CriticalFK.P1083.Gap1_of (@CriticalFK.P1084.Gap2_of h1) (@CriticalFK.P1085.Gap3_of h2 h3 h4 h5 h6 h7 h8) CriticalFK.P1086.Gap4_of)
