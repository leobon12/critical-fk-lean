import CriticalFK.P2006Plan
import CriticalFK.P2072
import CriticalFK.P2073
import CriticalFK.P2074
import CriticalFK.P2075
import CriticalFK.P2076
import CriticalFK.P2077Final

/-! The plan P2006 with all its pieces put in. -/

theorem CriticalFK.P2006.Gap2_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S02.CLE4SphereLaw)
    (h3 : CriticalFK.S08.P5_9)
    (h4 : CriticalFK.S10.P6_1)
    (h5 : CriticalFK.S43.U6_1a_signs)
    (h6 : CriticalFK.S10.P5_7_line)
    (h7 : CriticalFK.S07.P5_7a)
    (h8 : CriticalFK.S44.P5_3)
    (h9 : CriticalFK.S44.P5_3_mixed)
    (h10 : CriticalFK.S44.Q13_dense)
    (h11 : CriticalFK.S44.Q17_clock)
    (h12 : CriticalFK.S44.Q13_fork)
    (h13 : CriticalFK.S44.CriticalReadout_measurable)
    (h14 : CriticalFK.S44.Q17_law)
    (h15 : CriticalFK.S10.L6_8) :
    CriticalFK.P1553.Gap2 :=
  (@CriticalFK.P2006.Gap2_plan h1 (@CriticalFK.P2072.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2073.Gap2_of h2 h4 h1) (@CriticalFK.P2074.Gap3_of h2 h4) (@CriticalFK.P2075.Gap4_of h2 h4 h15 h1) (@CriticalFK.P2076.Gap5_of h2 h4 h15 h1) (@CriticalFK.P2077.Gap6_of h1))

theorem CriticalFK.P2006.Gap4_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S02.CLE4SphereLaw)
    (h3 : CriticalFK.S08.P5_9)
    (h4 : CriticalFK.S10.P6_1)
    (h5 : CriticalFK.S43.U6_1a_signs)
    (h6 : CriticalFK.S10.P5_7_line)
    (h7 : CriticalFK.S07.P5_7a)
    (h8 : CriticalFK.S44.P5_3)
    (h9 : CriticalFK.S44.P5_3_mixed)
    (h10 : CriticalFK.S44.Q13_dense)
    (h11 : CriticalFK.S44.Q17_clock)
    (h12 : CriticalFK.S44.Q13_fork)
    (h13 : CriticalFK.S44.CriticalReadout_measurable)
    (h14 : CriticalFK.S44.Q17_law)
    (h15 : CriticalFK.S10.L6_8) :
    CriticalFK.P1552.Gap4 :=
  (@CriticalFK.P2006.Gap4_plan h1 (@CriticalFK.P2072.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2073.Gap2_of h2 h4 h1) (@CriticalFK.P2074.Gap3_of h2 h4) (@CriticalFK.P2075.Gap4_of h2 h4 h15 h1) (@CriticalFK.P2076.Gap5_of h2 h4 h15 h1) (@CriticalFK.P2077.Gap6_of h1))
