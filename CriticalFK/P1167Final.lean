import CriticalFK.P1167Plan
import CriticalFK.P1223Main
import CriticalFK.P1224Main

/-! The plan P1167 with all its pieces put in. -/

theorem CriticalFK.P1167.Gap3_of :
    CriticalFK.P1084.Gap3 :=
  (@CriticalFK.P1167.Gap3_plan CriticalFK.P1223.Gap1_of CriticalFK.P1224.Gap2_of)
