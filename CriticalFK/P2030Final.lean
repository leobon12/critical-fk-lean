import CriticalFK.P2030Plan
import CriticalFK.P2284Exact
import CriticalFK.P2285
import CriticalFK.P2286

/-! The plan P2030 with all its pieces put in. -/

theorem CriticalFK.P2030.TiedGap5_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.I01.PrimaryExtractionExists)
    (h3 : CriticalFK.I01.MosaicLimitsExist)
    (h4 : CriticalFK.S48.TreeExists)
    (h5 : CriticalFK.S48.FanTheorem)
    (h6 : CriticalFK.S02.T1_1)
    (h7 : CriticalFK.S02.CLE4SphereLaw)
    (h8 : CriticalFK.S08.P5_9)
    (h9 : CriticalFK.S07.P5_3)
    (h10 : CriticalFK.S07.P5_3_complete)
    (h11 : CriticalFK.S07.P5_7_repaired)
    (h12 : CriticalFK.S10.P6_1)
    (h13 : CriticalFK.S10.U6_1a_signs)
    (h14 : CriticalFK.S43.U6_1a_signs)
    (h15 : CriticalFK.S44.P5_3)
    (h16 : CriticalFK.S44.P5_3_mixed)
    (h17 : CriticalFK.S44.Q13_dense)
    (h18 : CriticalFK.S44.Q17_clock) :
    CriticalFK.P2030.TiedGap5 :=
  (@CriticalFK.P2030.TiedGap5_plan h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 (@CriticalFK.P2284.Gap1_of h1 h4 h5) (@CriticalFK.P2285.Gap2_of h1 h4 h5) (@CriticalFK.P2286.Gap3_of h1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18))
