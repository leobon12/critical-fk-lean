import CriticalFK.P1103Plan
import CriticalFK.P1148
import CriticalFK.P1149

/-! The plan P1103 with all its pieces put in. -/

theorem CriticalFK.P1103.Gap4_of :
    CriticalFK.P1023.Gap4 :=
  (@CriticalFK.P1103.Gap4_of_plan CriticalFK.P1148.Gap1_of CriticalFK.P1149.Gap2_of)
