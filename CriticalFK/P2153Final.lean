import CriticalFK.P2153Plan
import CriticalFK.P2176
import CriticalFK.P2177
import CriticalFK.P2178Final
import CriticalFK.P2179Final
import CriticalFK.P2180Final
import CriticalFK.P2181Final
import CriticalFK.P2182
import CriticalFK.P2183

/-! The plan P2153 with all its pieces put in. -/

theorem CriticalFK.P2153.Gap19_of
    (h1 : CriticalFK.S02.T1_1)
    (h2 : CriticalFK.S02.CLE4SphereLaw)
    (h3 : CriticalFK.S08.P5_9)
    (h4 : CriticalFK.S10.P6_1)
    (h5 : CriticalFK.S43.U6_1a_signs)
    (h6 : CriticalFK.S48.TreeExists)
    (h7 : CriticalFK.S48.FanTheorem)
    (h8 : CriticalFK.S07.P5_3)
    (h9 : CriticalFK.S44.P5_3)
    (h10 : CriticalFK.S07.P5_7_repaired)
    (h11 : CriticalFK.S44.P5_3_mixed)
    (h12 : CriticalFK.S44.Q13_dense)
    (h13 : CriticalFK.S44.Q17_clock)
    (h14 : CriticalFK.S44.R_jumpNodes) :
    CriticalFK.P1548.Gap19 :=
  (@CriticalFK.P2153.Gap19_plan (@CriticalFK.P2176.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14) (@CriticalFK.P2177.Gap2_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2178.Gap3_of h6 h7 h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2179.Gap4_of h6 h7 h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2180.Gap5_of h6 h7 h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2181.Gap6_of h6 h7 h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2182.Gap7_of h6 h7) (@CriticalFK.P2183.Gap8_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) h6 h7)
