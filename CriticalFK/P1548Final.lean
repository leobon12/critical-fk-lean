import CriticalFK.P1548Plan
import CriticalFK.P2145
import CriticalFK.P2146
import CriticalFK.P2147
import CriticalFK.P2148
import CriticalFK.P2149
import CriticalFK.P2150
import CriticalFK.P2151Final
import CriticalFK.P2152
import CriticalFK.P2153Final

/-! The plan P1548 with all its pieces put in. -/

theorem CriticalFK.P1548.Gap3_of
    (h1 : CriticalFK.I01.MosaicLimitsExist)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.S08.P5_9)
    (h5 : CriticalFK.S02.CLE4SphereLaw)
    (h6 : CriticalFK.S02.T1_1)
    (h7 : CriticalFK.S10.U6_1b)
    (h8 : CriticalFK.S10.P6_1)
    (h9 : CriticalFK.S43.U6_1a_signs)
    (h10 : CriticalFK.S07.P5_3)
    (h11 : CriticalFK.S44.P5_3)
    (h12 : CriticalFK.S07.P5_7_repaired)
    (h13 : CriticalFK.S44.P5_3_mixed)
    (h14 : CriticalFK.S44.Q13_dense)
    (h15 : CriticalFK.S44.Q17_clock)
    (h16 : CriticalFK.I01.PrimaryExtractionExists)
    (h17 : CriticalFK.S44.R_jumpNodes) :
    CriticalFK.P1548.Gap3 :=
  (@CriticalFK.P1548.Gap3_plan h1 h2 h3 h4 h5 h6 h7 (@CriticalFK.P2145.Gap11_of h2 h3 h6 h5 h4) (@CriticalFK.P2146.Gap12_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15 h16 h1) (@CriticalFK.P2147.Gap13_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2148.Gap14_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2149.Gap15_of h2 h3 h5 h7) (@CriticalFK.P2150.Gap16_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2151.Gap17_of h2 h3 h16 h1 h6 h5 h4 h8 h9 h10 h11 h12 h13 h14 h15 h7) (@CriticalFK.P2152.Gap18_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2153.Gap19_of h6 h5 h4 h8 h9 h2 h3 h10 h11 h12 h13 h14 h15 h17))
