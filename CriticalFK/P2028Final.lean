import CriticalFK.P2028Plan
import CriticalFK.P2272
import CriticalFK.P2273
import CriticalFK.P2274
import CriticalFK.P2275

/-! The plan P2028 with all its pieces put in. -/

theorem CriticalFK.P2028.Gap3_of
    (h1 : CriticalFK.S07.P5_3)
    (h2 : CriticalFK.S44.P5_3)
    (h3 : CriticalFK.S07.P5_7_repaired)
    (h4 : CriticalFK.S44.P5_3_mixed)
    (h5 : CriticalFK.S44.Q13_dense)
    (h6 : CriticalFK.S44.Q17_clock)
    (h7 : CriticalFK.S44.Q13_fork)
    (h8 : CriticalFK.S10.P5_7_line)
    (h9 : CriticalFK.S07.P5_7a)
    (h10 : CriticalFK.S44.CriticalReadout_measurable)
    (h11 : CriticalFK.S44.Q17_law)
    (h12 : CriticalFK.S02.CLE4SphereLaw)
    (h13 : CriticalFK.S10.P6_1)
    (h14 : CriticalFK.S08.P5_9)
    (h15 : CriticalFK.S43.U6_1a_signs)
    (h16 : CriticalFK.S48.TreeExists)
    (h17 : CriticalFK.S48.FanTheorem)
    (h18 : CriticalFK.S44.R_jumpNodes)
    (h19 : CriticalFK.S10.L6_8)
    (h20 : CriticalFK.S44.Q13_fresh)
    (h21 : CriticalFK.S02.T1_1) :
    CriticalFK.P1899.Gap3 :=
  (@CriticalFK.P2028.Gap3_plan (@CriticalFK.P2272.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17) (@CriticalFK.P2273.Gap2_of h12 h13 h18) (@CriticalFK.P2274.Gap3_of h12 h13 h15 h19 h1 h3 h2 h4 h5 h6 h11 h10 h18 h20) (@CriticalFK.P2275.Gap4_of h21 h12 h14 h13 h15 h8 h19 h16 h17 h1 h3 h9 h2 h4 h5 h6 h11 h10 h7 h20))
