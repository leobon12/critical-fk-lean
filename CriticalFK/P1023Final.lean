import CriticalFK.P1023Plan
import CriticalFK.P1100Geometry
import CriticalFK.P1101
import CriticalFK.P1102
import CriticalFK.P1103Final

/-! The plan P1023 with all its pieces put in. -/

theorem CriticalFK.P1023.Gap8_of :
    CriticalFK.P801.Gap8 :=
  (@CriticalFK.P1023.Gap8_of_plan CriticalFK.P1100.Gap1_of CriticalFK.P1101.Gap2_of CriticalFK.P1102.Gap3_of CriticalFK.P1103.Gap4_of)
