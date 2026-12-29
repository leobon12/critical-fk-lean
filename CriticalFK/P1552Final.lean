import CriticalFK.P1552Plan
import CriticalFK.P2006Final
import CriticalFK.P2036
import CriticalFK.P2037
import CriticalFK.P2038
import CriticalFK.P2040Final
import CriticalFK.P2041
import CriticalFK.P2042
import CriticalFK.P2043Close8

/-! The plan P1552 with all its pieces put in. -/

theorem CriticalFK.P1552.Gap7_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S07.P5_3)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S07.P5_7_repaired)
    (h5 : CriticalFK.S44.P5_3_mixed)
    (h6 : CriticalFK.S44.Q13_dense)
    (h7 : CriticalFK.S44.Q17_clock)
    (h8 : CriticalFK.S48.TreeExists)
    (h9 : CriticalFK.S48.FanTheorem)
    (h10 : CriticalFK.S02.CLE4SphereLaw)
    (h11 : CriticalFK.S08.P5_9)
    (h12 : CriticalFK.S10.P6_1)
    (h13 : CriticalFK.S10.U6_1c_disk)
    (h14 : CriticalFK.S10.U6_1c_removal)
    (h15 : CriticalFK.S43.U6_1a_signs)
    (h16 : CriticalFK.S10.U6_1a)
    (h17 : CriticalFK.S10.U6_2a)
    (h18 : CriticalFK.S10.L6_5)
    (h19 : CriticalFK.S10.P5_7_line)
    (h20 : CriticalFK.S07.P5_7a)
    (h21 : CriticalFK.S44.Q13_fork)
    (h22 : CriticalFK.S44.CritMap_exists)
    (h23 : CriticalFK.S44.Q13_trunk)
    (h24 : CriticalFK.S44.Q13_loops)
    (h25 : CriticalFK.S44.Q13_meet)
    (h26 : CriticalFK.S44.CriticalReadout_measurable)
    (h27 : CriticalFK.S44.Q17_law)
    (h28 : CriticalFK.S44.Q13_transport)
    (h29 : CriticalFK.S44.Q16_curve)
    (h30 : CriticalFK.S10.L6_8)
    (h31 : CriticalFK.S44.R_jumpNodes)
    (h32 : CriticalFK.S02.T1_1)
    (h33 : CriticalFK.S07.P5_3_complete)
    (h34 : CriticalFK.S10.U6_1a_signs) :
    CriticalFK.K13.Gap7 :=
  (@CriticalFK.P1552.Gap7_plan h1 (@CriticalFK.P2036.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9) (@CriticalFK.P2037.Gap2_of h1 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h3 h5 h6 h7 h21 h22 h23 h24 h25 h26 h27) (@CriticalFK.P2038.Gap3_of h10 h12 h19 h28 h29 h7) (@CriticalFK.P2006.Gap4_of h1 h10 h11 h12 h15 h19 h20 h3 h5 h6 h7 h21 h26 h27 h30) (@CriticalFK.P2040.Gap5_of h1 h2 h3 h4 h5 h6 h7 h21 h19 h20 h26 h27 h10 h12 h30 h29 h11 h15 h8 h9 h13 h14) (@CriticalFK.P2041.Gap6_of h1 h10 h11 h12 h15 h19 h20 h3 h5 h6 h7 h21 h26 h27 h30 h2 h4) (@CriticalFK.P2042.Gap7_of h31 h10 h12 h2 h3 h4 h5 h6 h7 h26 h27) (@CriticalFK.P2043.Gap8_closed h1 h10 h32 h33 h4 h20 h11 h30 h19 h12 h34 h13 h14 h26 h3 h5 h6 h21 h29 h7 h27 h31 h9 h8))
