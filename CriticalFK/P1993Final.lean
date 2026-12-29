import CriticalFK.P1993Plan
import CriticalFK.P2008Last
import CriticalFK.P2042
import CriticalFK.P2043Last
import CriticalFK.P2054
import CriticalFK.P2055
import CriticalFK.P2056
import CriticalFK.P2057Close
import CriticalFK.P2058Final

/-! The plan P1993 with all its pieces put in. -/

theorem CriticalFK.P1993.Gap7_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.S02.CLE4SphereLaw)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1)
    (h7 : CriticalFK.S43.U6_1a_signs)
    (h8 : CriticalFK.S44.P5_7_line)
    (h9 : CriticalFK.S44.P5_7a)
    (h10 : CriticalFK.S07.P5_3)
    (h11 : CriticalFK.S44.P5_3)
    (h12 : CriticalFK.S07.P5_7_repaired)
    (h13 : CriticalFK.S44.P5_3_mixed)
    (h14 : CriticalFK.S44.Q13_dense)
    (h15 : CriticalFK.S44.Q17_clock)
    (h16 : CriticalFK.S44.Q13_fork)
    (h17 : CriticalFK.S44.Q16_curve)
    (h18 : CriticalFK.S44.Q17_law)
    (h19 : CriticalFK.S10.P5_7_line)
    (h20 : CriticalFK.S44.CriticalReadout_measurable)
    (h21 : CriticalFK.S44.R_jumpNodes)
    (h22 : CriticalFK.S44.Q13_fresh)
    (h23 : CriticalFK.S10.L6_8)
    (h24 : CriticalFK.S07.P5_7a)
    (h25 : CriticalFK.S10.U6_1c_disk)
    (h26 : CriticalFK.S10.U6_1c_removal)
    (h27 : CriticalFK.S02.T1_1)
    (h28 : CriticalFK.S07.P5_3_complete)
    (h29 : CriticalFK.S10.U6_1a_signs) :
    CriticalFK.P1998.Gap7 :=
  (@CriticalFK.P1993.Gap7_plan h1 (@CriticalFK.P2054.Gap1_of h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18) (@CriticalFK.P2055.Gap2_of h4 h6 h7 h19 h10 h12 h11 h13 h14 h15 h18 h20 h21 h22) (@CriticalFK.P2056.Gap3_of h4 h6 h23 h7 h2 h3 h11 h14 h22) (@CriticalFK.P2057.Gap4_of h21 h4 h6 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2058.Gap5_of h4 h6 h19 h24 h11 h13 h14 h15 h16 h20 h18 h5 h25 h26 h7 h10 h12 h2 h3 h17) (@CriticalFK.P2042.Gap6_of h21 h4 h6 h10 h11 h12 h13 h14 h15 h20 h18 h7 h22) (@CriticalFK.P2043.Gap7_of h4 h27 h28 h12 h24 h5 h19 h6 h29 h25 h26 h20 h11 h13 h8 h9 h14 h16 h22 h17 h15 h18 h21 h3 h2) (@CriticalFK.P2008.Gap8_of h4 h27 h28 h12 h24 h5 h19 h6 h29 h25 h26 h20 h11 h13 h14 h16 h22 h17 h15 h18 h21 h3 h2))
