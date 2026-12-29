import CriticalFK.P1414
import CriticalFK.P1415
import CriticalFK.P1416
import CriticalFK.P1417Final
import CriticalFK.P523Plan
import CriticalFK.P523QuantileTools
import CriticalFK.P523Two

/-! The plan P523 with all its pieces put in. -/

theorem CriticalFK.P523.QuantileLevelChange_of
    (h1 : CriticalFK.I01.OrdinaryExtractionInput)
    (h2 : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h3 : CriticalFK.I01.P9_7)
    (h4 : CriticalFK.I01.OrdinaryExtractionExists)
    (h5 : CriticalFK.I01.OrdinaryShortcutInput) :
    CriticalFK.I01.QuantileLevelChange :=
  (@CriticalFK.P523.QuantileLevelChange_plan (@CriticalFK.P1414.Gap1_of h1 h2) (@CriticalFK.P1415.Gap2_of h3 h1 h2) (@CriticalFK.P1416.Gap3_of h4) (@CriticalFK.P1417.Gap4_of h4 h5))
