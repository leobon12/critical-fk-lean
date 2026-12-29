import CriticalFK.P1771
import CriticalFK.P1998Plan
import CriticalFK.P2023Final
import CriticalFK.P2024Final
import CriticalFK.P2025Final

/-! The plan P1998 with all its pieces put in. -/

theorem CriticalFK.P1998.TwinEntries_of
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
    (h15 : CriticalFK.S43.WholePlaneMobius)
    (h16 : CriticalFK.S09.LabelInput_critical)
    (h17 : CriticalFK.S44.Q17_law) :
    CriticalFK.P1622.TwinEntries :=
  (@CriticalFK.P1998.TwinEntries_plan (@CriticalFK.P2023.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15) (@CriticalFK.P2024.Gap2_of h9 h11 h16 h12 h13 h1 h2 h8 h10 h3 h5) (@CriticalFK.P2025.Gap3_of h1 h2 h3 h5 h4 h6 h7 h8 h9 h10 h11 h12 h13 h17) (@CriticalFK.P1771.Gap3_of h1 h2) h1 h2 h3 h5 h14 h15)
