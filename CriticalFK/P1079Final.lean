import CriticalFK.P1079Plan
import CriticalFK.P1125
import CriticalFK.P1126
import CriticalFK.P1127

/-! The plan P1079 with all its pieces put in. -/

theorem CriticalFK.P1079.Gap5_of :
    CriticalFK.P1013.Gap5 :=
  (@CriticalFK.P1079.Gap5_plan CriticalFK.P1125.Gap1_of CriticalFK.P1126.Gap2_of CriticalFK.P1127.Gap3_of)
