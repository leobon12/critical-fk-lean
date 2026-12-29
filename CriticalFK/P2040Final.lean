import CriticalFK.P2040Plan
import CriticalFK.P2161
import CriticalFK.P2206
import CriticalFK.P2207
import CriticalFK.P2208
import CriticalFK.P2209
import CriticalFK.P2210
import CriticalFK.P2211
import CriticalFK.P2212

/-! The plan P2040 with all its pieces put in. -/

theorem CriticalFK.P2040.Gap5_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S07.P5_3)
    (h3 : CriticalFK.S44.P5_3)
    (h4 : CriticalFK.S07.P5_7_repaired)
    (h5 : CriticalFK.S44.P5_3_mixed)
    (h6 : CriticalFK.S44.Q13_dense)
    (h7 : CriticalFK.S44.Q17_clock)
    (h8 : CriticalFK.S44.Q13_fork)
    (h9 : CriticalFK.S10.P5_7_line)
    (h10 : CriticalFK.S07.P5_7a)
    (h11 : CriticalFK.S44.CriticalReadout_measurable)
    (h12 : CriticalFK.S44.Q17_law)
    (h13 : CriticalFK.S02.CLE4SphereLaw)
    (h14 : CriticalFK.S10.P6_1)
    (h15 : CriticalFK.S10.L6_8)
    (h16 : CriticalFK.S44.Q16_curve)
    (h17 : CriticalFK.S08.P5_9)
    (h18 : CriticalFK.S43.U6_1a_signs)
    (h19 : CriticalFK.S48.TreeExists)
    (h20 : CriticalFK.S48.FanTheorem)
    (h21 : CriticalFK.S10.U6_1c_disk)
    (h22 : CriticalFK.S10.U6_1c_removal) :
    CriticalFK.P1552.Gap5 :=
  (@CriticalFK.P2040.Gap5_plan h1 (@CriticalFK.P2206.Gap1_of h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2207.Gap2_of h3 h5 h6 h7 h8 h11 h12 h13 h14) (@CriticalFK.P2208.Gap3_of h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2209.Gap4_of h13 h14 h3 h6 h7) (@CriticalFK.P2210.Gap5_of h13 h14 h15 h9 h16 h7) (@CriticalFK.P2211.Gap6_of h13 h17 h14 h15 h18 h9 h10 h19 h20 h2 h4 h3 h5 h6 h7 h8 h11 h12) (@CriticalFK.P2212.Gap7_of h13 h17 h14 h15 h18 h9 h10 h19 h20 h2 h4 h3 h5 h6 h16 h7 h8 h11 h12) (@CriticalFK.P2161.Gap8_of h13 h17 h14 h21 h22 h18 h9 h10 h2 h4 h3 h5 h6 h7 h8 h11 h12))
