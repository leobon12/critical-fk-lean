import CriticalFK.P1384Plan
import CriticalFK.P1384Shared
import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1631Final

/-! The plan P1384 with all its pieces put in. -/

theorem CriticalFK.P1384.Gap3_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.CommonExtractionExists)
    (h4 : CriticalFK.I01.P8_5)
    (h5 : CriticalFK.I01.L7_26_actual)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S10.P6_1)
    (h9 : CriticalFK.I01.WholeWallExhaustion) :
    CriticalFK.P703.Gap3 :=
  (@CriticalFK.P1384.Gap3_plan (@CriticalFK.P1631.Gap1_of h1 h2) (@CriticalFK.P1384.Gap2_of_shared (@CriticalFK.P1513.Gap1_of h1 h2)) (@CriticalFK.P1384.Gap3_of_shared (@CriticalFK.P1514.Gap2_of h1 h2)) h3 h4 h5 h6 h7 h8 h9)
