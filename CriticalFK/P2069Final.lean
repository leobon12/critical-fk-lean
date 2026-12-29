import CriticalFK.P2069Plan
import CriticalFK.P2110Close
import CriticalFK.P2111
import CriticalFK.P2112
import CriticalFK.P2113Close
import CriticalFK.P2114Final
import CriticalFK.P2115
import CriticalFK.P2116
import CriticalFK.P2117

/-! The plan P2069 with all its pieces put in. -/

theorem CriticalFK.P2069.Gap4_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.FieldInputMeasurable)
    (h4 : CriticalFK.S02.T1_1)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S07.P5_3_complete)
    (h8 : CriticalFK.S07.P5_7_repaired)
    (h9 : CriticalFK.S10.P6_1)
    (h10 : CriticalFK.S10.U6_1a_signs)
    (h11 : CriticalFK.S44.P5_3)
    (h12 : CriticalFK.S44.P5_3_mixed)
    (h13 : CriticalFK.S44.Q13_dense)
    (h14 : CriticalFK.S44.Q17_clock)
    (h15 : CriticalFK.S43.U6_1a_signs)
    (h16 : CriticalFK.S07.P5_3) :
    CriticalFK.P1995.Gap4 :=
  (@CriticalFK.P2069.Gap4_plan h1 h2 (@CriticalFK.P2110.Gap1_of h3 h1 h2 h4 h5) (@CriticalFK.P2111.Gap2_of h3 h1 h2 h4 h5) (@CriticalFK.P2112.Gap3_of h3 h1 h2 h4 h5) (@CriticalFK.P2113.Gap4_closed h3 h6 h4 h7 h8 h5 h9 h10 h11 h12 h13 h14 h2 h1) (@CriticalFK.P2114.Gap5_of h3 h1 h2 h4 h5 h6 h9 h15 h16 h11 h8 h12 h13 h14) (@CriticalFK.P2115.Gap6_of h3 h1 h2) (@CriticalFK.P2116.Gap7_of h3 h1 h2) (@CriticalFK.P2117.Gap8_of h3 h1 h2))
