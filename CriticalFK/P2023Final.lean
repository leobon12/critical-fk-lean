import CriticalFK.P2023Plan
import CriticalFK.P2214
import CriticalFK.P2215
import CriticalFK.P2216

/-! The plan P2023 with all its pieces put in. -/

theorem CriticalFK.P2023.Gap1_of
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
    (h14 : CriticalFK.S43.WholePlane)
    (h15 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.P1998.Gap1 :=
  (@CriticalFK.P2023.Gap1_plan (@CriticalFK.P2214.Gap1_of h1 h2) (@CriticalFK.P2215.Gap2_of h3 h4 h5 h6 h7 h1 h2 h8 h9 h10 h11 h12 h13) CriticalFK.P2216.Gap3_of h1 h2 h3 h5 h14 h15)
