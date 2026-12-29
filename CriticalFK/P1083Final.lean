import CriticalFK.P1083Plan
import CriticalFK.P1146Square
import CriticalFK.P1147

/-! The plan P1083 with all its pieces put in. -/

theorem CriticalFK.P1083.Gap1_of :
    CriticalFK.P1024.Gap1 :=
  (@CriticalFK.P1083.Gap1_plan CriticalFK.P1146.Gap1_of CriticalFK.P1147.Gap2_of)
