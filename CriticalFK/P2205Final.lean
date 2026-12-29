import CriticalFK.P2203
import CriticalFK.P2204
import CriticalFK.P2205Plan
import CriticalFK.P2268
import CriticalFK.P2269
import CriticalFK.P2270
import CriticalFK.P2271

/-! The plan P2205 with all its pieces put in. -/

theorem CriticalFK.P2205.Gap7_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S02.CLE4SphereLaw)
    (h5 : CriticalFK.S08.P5_9)
    (h6 : CriticalFK.S10.P6_1)
    (h7 : CriticalFK.S43.U6_1a_signs)
    (h8 : CriticalFK.S07.P5_3)
    (h9 : CriticalFK.S44.P5_3)
    (h10 : CriticalFK.S07.P5_7_repaired)
    (h11 : CriticalFK.S44.P5_3_mixed)
    (h12 : CriticalFK.S44.Q13_dense)
    (h13 : CriticalFK.S44.Q17_clock)
    (h14 : CriticalFK.S44.Q17_law) :
    CriticalFK.P2025.Gap7 :=
  (@CriticalFK.P2205.Gap7_plan (@CriticalFK.P2268.Gap1_of h1 h2) (@CriticalFK.P2269.Gap2_of h1 h2) (@CriticalFK.P2270.Gap3_of h1 h2) (@CriticalFK.P2271.Gap4_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2203.Gap5_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2204.Gap6_of h1 h2) h1 h2)
