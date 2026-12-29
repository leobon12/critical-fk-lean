import CriticalFK.P1193Plan
import CriticalFK.P1588
import CriticalFK.P1589Gap
import CriticalFK.P1590
import CriticalFK.P1591Main
import CriticalFK.P1592Gap

/-! The plan P1193 with all its pieces put in. -/

theorem CriticalFK.P1193.Gap5_of
    (h1 : CriticalFK.S48.TreeExists) :
    CriticalFK.P564.Gap5 :=
  (@CriticalFK.P1193.Gap5_plan h1 CriticalFK.P1588.Gap1_of CriticalFK.P1589.Gap2_of CriticalFK.P1590.Gap3_of CriticalFK.P1591.Gap4_of CriticalFK.P1592.Gap5_of)
