import CriticalFK.P1039Tree
import CriticalFK.P1040
import CriticalFK.P1041Main
import CriticalFK.P990Plan

/-! The plan P990 with all its pieces put in. -/

theorem CriticalFK.P990.Gap7_of :
    CriticalFK.P609.Gap7 :=
  (@CriticalFK.P990.Gap7_plan CriticalFK.P1039.Gap1_of CriticalFK.P1040.Gap2_of CriticalFK.P1041.Gap3_of)
