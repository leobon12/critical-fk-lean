import CriticalFK.P1067
import CriticalFK.P1068Inj
import CriticalFK.P980Plan

/-! The plan P980 with all its pieces put in. -/

theorem CriticalFK.P980.Gap1_of :
    CriticalFK.P933.Gap1 :=
  (@CriticalFK.P980.Gap1_plan CriticalFK.P1067.Gap1_of CriticalFK.P1068.Gap2_of)
