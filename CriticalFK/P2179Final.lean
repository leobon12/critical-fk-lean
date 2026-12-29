import CriticalFK.P2179Plan
import CriticalFK.P2248
import CriticalFK.P2249Final
import CriticalFK.P2250
import CriticalFK.P2251
import CriticalFK.P2252
import CriticalFK.P2253

/-! The plan P2179 with all its pieces put in. -/

theorem CriticalFK.P2179.Gap4_of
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
    CriticalFK.P2153.Gap4 :=
  (@CriticalFK.P2179.Gap4_plan (@CriticalFK.P2248.Gap1_of h1 h2) (@CriticalFK.P2249.Gap2_of h1 h2) (@CriticalFK.P2250.Gap3_of h1 h2) (@CriticalFK.P2251.Gap4_of h1 h2) (@CriticalFK.P2252.Gap5_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2253.Gap6_of h1 h2) h1 h2)
