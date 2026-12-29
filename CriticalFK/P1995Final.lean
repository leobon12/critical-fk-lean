import CriticalFK.P1995Plan
import CriticalFK.P2066
import CriticalFK.P2067Final
import CriticalFK.P2068Final
import CriticalFK.P2069Final
import CriticalFK.P2070
import CriticalFK.P2071

/-! The plan P1995 with all its pieces put in. -/

theorem CriticalFK.P1995.WiredTwins_of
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
    (h21 : CriticalFK.S44.Q13_trunk)
    (h22 : CriticalFK.S07.P5_3_complete)
    (h23 : CriticalFK.S10.U6_1a_signs)
    (h24 : CriticalFK.I01.PrimaryExtractionExists)
    (h25 : CriticalFK.I01.MosaicLimitsExist) :
    CriticalFK.P1995.WiredTwins :=
  (@CriticalFK.P1995.WiredTwins_plan h1 (@CriticalFK.P2066.Gap1_of h2 h3) (@CriticalFK.P2067.Gap2_of h1 h2 h3) (@CriticalFK.P2068.Gap3_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21) (@CriticalFK.P2069.Gap4_of h2 h3 h1 h4 h5 h12 h22 h8 h13 h23 h7 h9 h10 h11 h14 h6) (@CriticalFK.P2070.Gap5_of h1 h2 h3 h24 h25) (@CriticalFK.P2071.Gap6_of h2 h3 h4 h5))
