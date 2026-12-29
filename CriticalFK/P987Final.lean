import CriticalFK.P1026
import CriticalFK.P1027Main
import CriticalFK.P1028Main
import CriticalFK.P987Plan

/-! The plan P987 with all its pieces put in. -/

theorem CriticalFK.P987.Gap4_of :
    CriticalFK.P609.Gap4 :=
  (@CriticalFK.P987.Gap4_plan CriticalFK.P1026.Gap1_of CriticalFK.P1027.Gap2_of CriticalFK.P1028.Gap3_of)
