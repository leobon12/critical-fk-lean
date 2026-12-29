import CriticalFK.P1077Plan
import CriticalFK.P1109
import CriticalFK.P1110Main
import CriticalFK.P1111

/-! The plan P1077 with all its pieces put in. -/

theorem CriticalFK.P1077.Gap3_of :
    CriticalFK.P1013.Gap3 :=
  (@CriticalFK.P1077.Gap3_plan CriticalFK.P1109.Gap1_of CriticalFK.P1110.Gap2_of CriticalFK.P1111.Gap3_of)
