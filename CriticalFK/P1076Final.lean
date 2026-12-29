import CriticalFK.P1076Plan
import CriticalFK.P1121
import CriticalFK.P1122

/-! The plan P1076 with all its pieces put in. -/

theorem CriticalFK.P1076.Gap2_of :
    CriticalFK.P1013.Gap2 :=
  (@CriticalFK.P1076.Gap2_of_plan CriticalFK.P1121.Gap1_of CriticalFK.P1122.Gap2_of)
