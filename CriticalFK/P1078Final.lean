import CriticalFK.P1078Plan
import CriticalFK.P1143
import CriticalFK.P1144
import CriticalFK.P1145Main

/-! The plan P1078 with all its pieces put in. -/

theorem CriticalFK.P1078.Gap4_of :
    CriticalFK.P1013.Gap4 :=
  (@CriticalFK.P1078.Gap4_plan CriticalFK.P1143.Gap1_of CriticalFK.P1144.Gap2_of CriticalFK.P1145.Gap3_of)
