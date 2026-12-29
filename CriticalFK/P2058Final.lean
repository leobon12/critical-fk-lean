import CriticalFK.P2058Plan
import CriticalFK.P2160
import CriticalFK.P2161
import CriticalFK.P2162
import CriticalFK.P2163

/-! The plan P2058 with all its pieces put in. -/

theorem CriticalFK.P2058.Gap5_of
    (h1 : CriticalFK.S02.CLE4SphereLaw)
    (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S10.P5_7_line)
    (h4 : CriticalFK.S07.P5_7a)
    (h5 : CriticalFK.S44.P5_3)
    (h6 : CriticalFK.S44.P5_3_mixed)
    (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S44.Q17_clock)
    (h9 : CriticalFK.S44.Q13_fork)
    (h10 : CriticalFK.S44.CriticalReadout_measurable)
    (h11 : CriticalFK.S44.Q17_law)
    (h12 : CriticalFK.S08.P5_9)
    (h13 : CriticalFK.S10.U6_1c_disk)
    (h14 : CriticalFK.S10.U6_1c_removal)
    (h15 : CriticalFK.S43.U6_1a_signs)
    (h16 : CriticalFK.S07.P5_3)
    (h17 : CriticalFK.S07.P5_7_repaired)
    (h18 : CriticalFK.S48.TreeExists)
    (h19 : CriticalFK.S48.FanTheorem)
    (h20 : CriticalFK.S44.Q16_curve) :
    CriticalFK.P1993.Gap5 :=
  (@CriticalFK.P2058.Gap5_plan (@CriticalFK.P2160.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) (@CriticalFK.P2161.Gap2_of h1 h12 h2 h13 h14 h15 h3 h4 h16 h17 h5 h6 h7 h8 h9 h10 h11) (@CriticalFK.P2162.Gap3_of h1 h2 h3 h18 h19 h16 h17 h4 h5 h6 h7 h8 h11 h10 h9 h20) (@CriticalFK.P2163.Gap4_of h1 h2 h16 h17 h4 h5 h6 h7 h8 h11 h10 h9))
