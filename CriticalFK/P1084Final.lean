import CriticalFK.P1084Plan
import CriticalFK.P1165
import CriticalFK.P1166Closed
import CriticalFK.P1167Final

/-! The plan P1084 with all its pieces put in. -/

theorem CriticalFK.P1084.Gap2_of
    (h1 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P1024.Gap2 :=
  (@CriticalFK.P1084.Gap2_plan CriticalFK.P1165.Gap1_of (@CriticalFK.P1166.Gap2_of h1) CriticalFK.P1167.Gap3_of)
