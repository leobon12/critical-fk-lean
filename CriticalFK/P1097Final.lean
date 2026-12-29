import CriticalFK.P1097Plan
import CriticalFK.P1132
import CriticalFK.P1133Trace
import CriticalFK.P1134

/-! The plan P1097 with all its pieces put in. -/

theorem CriticalFK.P1097.Gap2_of :
    CriticalFK.P1020.Gap2 :=
  (@CriticalFK.P1097.Gap2_plan CriticalFK.P1132.Gap1_of CriticalFK.P1133.Gap2_of CriticalFK.P1134.Gap3_of)
