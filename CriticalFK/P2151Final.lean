import CriticalFK.P2151Plan
import CriticalFK.P2169
import CriticalFK.P2170
import CriticalFK.P2171
import CriticalFK.P2172
import CriticalFK.P2173
import CriticalFK.P2174

/-! The plan P2151 with all its pieces put in. -/

theorem CriticalFK.P2151.Gap17_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.PrimaryExtractionExists)
    (h4 : CriticalFK.I01.MosaicLimitsExist)
    (h5 : CriticalFK.S02.T1_1)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S10.P6_1)
    (h9 : CriticalFK.S43.U6_1a_signs)
    (h10 : CriticalFK.S07.P5_3)
    (h11 : CriticalFK.S44.P5_3)
    (h12 : CriticalFK.S07.P5_7_repaired)
    (h13 : CriticalFK.S44.P5_3_mixed)
    (h14 : CriticalFK.S44.Q13_dense)
    (h15 : CriticalFK.S44.Q17_clock)
    (h16 : CriticalFK.S10.U6_1b) :
    CriticalFK.P1548.Gap17 :=
  (@CriticalFK.P2151.Gap17_plan h1 h2 h3 h4 (@CriticalFK.P2169.Gap1_of h1 h2) (@CriticalFK.P2170.Gap2_of h1 h2) (@CriticalFK.P2171.Gap3_of h5 h6 h7 h8 h9 h1 h2 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2172.Gap4_of h1 h2) (@CriticalFK.P2173.Gap5_of h1 h2) (@CriticalFK.P2174.Gap6_of h6 h16 h1 h2))
