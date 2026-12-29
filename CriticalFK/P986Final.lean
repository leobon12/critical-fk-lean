import CriticalFK.P1059Main
import CriticalFK.P1060Main
import CriticalFK.P1061
import CriticalFK.P986Plan

/-! The plan P986 with all its pieces put in. -/

theorem CriticalFK.P986.Gap3_of :
    CriticalFK.P609.Gap3 :=
  (@CriticalFK.P986.Gap3_of_plan CriticalFK.P1059.Gap1_of CriticalFK.P1060.Gap2_of CriticalFK.P1061.Gap3_of)
