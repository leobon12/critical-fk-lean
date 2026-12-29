import CriticalFK.P2181Plan
import CriticalFK.P2261
import CriticalFK.P2262
import CriticalFK.P2263
import CriticalFK.P2264
import CriticalFK.P2265
import CriticalFK.P2266

/-! The plan P2181 with all its pieces put in. -/

theorem CriticalFK.P2181.Gap6_of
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
    (h13 : CriticalFK.S44.Q17_clock) :
    CriticalFK.P2153.Gap6 :=
  (@CriticalFK.P2181.Gap6_plan (@CriticalFK.P2261.Gap1_of h1 h2) (@CriticalFK.P2262.Gap2_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2263.Gap3_of h1 h2) (@CriticalFK.P2264.Gap4_of h1 h2) (@CriticalFK.P2265.Gap5_of h1 h2) (@CriticalFK.P2266.Gap6_of h1 h2) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
