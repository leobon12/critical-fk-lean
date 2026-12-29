import CriticalFK.P2180Plan
import CriticalFK.P2254
import CriticalFK.P2255
import CriticalFK.P2256
import CriticalFK.P2257
import CriticalFK.P2258
import CriticalFK.P2259
import CriticalFK.P2260

/-! The plan P2180 with all its pieces put in. -/

theorem CriticalFK.P2180.Gap5_of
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
    CriticalFK.P2153.Gap5 :=
  (@CriticalFK.P2180.Gap5_plan (@CriticalFK.P2254.Gap1_of h1 h2) (@CriticalFK.P2255.Gap2_of h1 h2) (@CriticalFK.P2256.Gap3_of h1 h2) (@CriticalFK.P2257.Gap4_of h1 h2) (@CriticalFK.P2258.Gap5_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2259.Gap6_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) (@CriticalFK.P2260.Gap7_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) h1 h2)
