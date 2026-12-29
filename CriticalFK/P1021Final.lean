import CriticalFK.P1021Plan
import CriticalFK.P1119
import CriticalFK.P1120Final

/-! The plan P1021 with all its pieces put in. -/

theorem CriticalFK.P1021.Gap6_of :
    CriticalFK.P801.Gap6 :=
  (@CriticalFK.P1021.Gap6_plan CriticalFK.P1119.Gap1_of CriticalFK.P1120.Gap2_of)
