import CriticalFK.P1408
import CriticalFK.P1409
import CriticalFK.P1410Gap3
import CriticalFK.P1411
import CriticalFK.P1412Graph
import CriticalFK.P1413
import CriticalFK.P522Plan

/-! The plan P522 with all its pieces put in. -/

theorem CriticalFK.P522.E9_9_actual_of
    (h1 : CriticalFK.I01.OrdinaryExtractionInput)
    (h2 : CriticalFK.I01.OrdinaryShortcutInput)
    (h3 : CriticalFK.S17.L9_4) :
    CriticalFK.I01.E9_9_actual :=
  (@CriticalFK.P522.E9_9_actual_plan h1 (@CriticalFK.P1408.Gap1_of h2 h3) CriticalFK.P1409.Gap2_of CriticalFK.P1410.Gap3_of)

theorem CriticalFK.P522.U9_5a_actual_of
    (h1 : CriticalFK.I01.OrdinaryExtractionInput) :
    CriticalFK.I01.U9_5a_actual :=
  (@CriticalFK.P522.U9_5a_actual_plan h1 CriticalFK.P1411.Gap4_of CriticalFK.P1412.Gap5_of CriticalFK.P1413.Gap6_of)
