import CriticalFK.P1015Plan
import CriticalFK.P1087
import CriticalFK.P1088

/-! The plan P1015 with all its pieces put in. -/

theorem CriticalFK.P1015.Gap13_of :
    CriticalFK.P801.Gap13 :=
  (@CriticalFK.P1015.Gap13_plan CriticalFK.P1087.Gap1_of CriticalFK.P1088.Gap2_of)
