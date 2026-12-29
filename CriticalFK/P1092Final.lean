import CriticalFK.P1092Plan
import CriticalFK.P1220Main
import CriticalFK.P1221Main
import CriticalFK.P1222

/-! The plan P1092 with all its pieces put in. -/

theorem CriticalFK.P1092.Gap1_of :
    CriticalFK.P1022.Gap1 :=
  (@CriticalFK.P1092.Gap1_plan CriticalFK.P1220.Gap1_of CriticalFK.P1221.Gap2_of CriticalFK.P1222.Gap3_of)
