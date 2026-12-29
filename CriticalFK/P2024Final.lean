import CriticalFK.P2024Plan
import CriticalFK.P2192
import CriticalFK.P2193
import CriticalFK.P2194
import CriticalFK.P2195
import CriticalFK.P2196
import CriticalFK.P2197
import CriticalFK.P2198

/-! The plan P2024 with all its pieces put in. -/

theorem CriticalFK.P2024.Gap2_of
    (h1 : CriticalFK.S44.P5_3)
    (h2 : CriticalFK.S44.P5_3_mixed)
    (h3 : CriticalFK.S09.LabelInput_critical)
    (h4 : CriticalFK.S44.Q13_dense)
    (h5 : CriticalFK.S44.Q17_clock)
    (h6 : CriticalFK.S48.TreeExists)
    (h7 : CriticalFK.S48.FanTheorem)
    (h8 : CriticalFK.S07.P5_3)
    (h9 : CriticalFK.S07.P5_7_repaired)
    (h10 : CriticalFK.S02.T1_1)
    (h11 : CriticalFK.S08.P5_9) :
    CriticalFK.P1998.Gap2 :=
  (@CriticalFK.P2024.Gap2_plan (@CriticalFK.P2192.Gap1_of h1 h2 h3) (@CriticalFK.P2193.Gap2_of h1 h2 h3 h4 h5) (@CriticalFK.P2194.Gap3_of h6 h7 h8 h1 h9 h2 h4 h5) (@CriticalFK.P2195.Gap4_of h6 h7 h10 h11) (@CriticalFK.P2196.Gap5_of h6 h7) (@CriticalFK.P2197.Gap6_of h6 h7 h10 h11) (@CriticalFK.P2198.Gap7_of h6 h7 h10 h11))
