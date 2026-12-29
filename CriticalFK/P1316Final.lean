import CriticalFK.P1316Plan
import CriticalFK.P1365
import CriticalFK.P1366

/-! The plan P1316 with all its pieces put in. -/

theorem CriticalFK.P1316.Gap1_of :
    CriticalFK.P1246.Gap1 :=
  (@CriticalFK.P1316.Gap1_plan CriticalFK.P1365.Gap1_of CriticalFK.P1366.Gap2_of)
