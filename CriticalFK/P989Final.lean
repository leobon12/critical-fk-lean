import CriticalFK.P1032
import CriticalFK.P1033
import CriticalFK.P989Plan

/-! The plan P989 with all its pieces put in. -/

theorem CriticalFK.P989.Gap6_of :
    CriticalFK.P609.Gap6 :=
  (@CriticalFK.P989.Gap6_of_plan CriticalFK.P1032.Gap1_of CriticalFK.P1033.Gap2_of)
