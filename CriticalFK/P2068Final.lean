import CriticalFK.P2068Plan
import CriticalFK.P2078Limits
import CriticalFK.P2080
import CriticalFK.P2103
import CriticalFK.P2104
import CriticalFK.P2105

/-! The plan P2068 with all its pieces put in. -/

theorem CriticalFK.P2068.Gap3_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.S02.T1_1)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S07.P5_3)
    (h7 : CriticalFK.S44.P5_3)
    (h8 : CriticalFK.S07.P5_7_repaired)
    (h9 : CriticalFK.S44.P5_3_mixed)
    (h10 : CriticalFK.S44.Q13_dense)
    (h11 : CriticalFK.S44.Q17_clock)
    (h12 : CriticalFK.S02.CLE4SphereLaw)
    (h13 : CriticalFK.S10.P6_1)
    (h14 : CriticalFK.S43.U6_1a_signs)
    (h15 : CriticalFK.S44.Q13_loops)
    (h16 : CriticalFK.S44.Q13_meet)
    (h17 : CriticalFK.S44.Q13_chart)
    (h18 : CriticalFK.S44.Q13_fresh)
    (h19 : CriticalFK.S44.Q13_transport)
    (h20 : CriticalFK.S44.CritMap_exists)
    (h21 : CriticalFK.S44.Q13_trunk) :
    CriticalFK.P1995.Gap3 :=
  (@CriticalFK.P2068.Gap3_plan h1 h2 h3 (@CriticalFK.P2078.Gap1_of h2 h3) (@CriticalFK.P2080.Gap3_of h2 h3 h4 h5) (@CriticalFK.P2103.Gap1_of h2 h3 h4 h5) (@CriticalFK.P2104.Gap2_of h6 h7 h8 h9 h10 h11 h2 h3) (@CriticalFK.P2105.Gap3_of h4 h12 h5 h13 h14 h2 h3 h7 h15 h16 h10 h11 h17 h18 h19 h20 h21))
