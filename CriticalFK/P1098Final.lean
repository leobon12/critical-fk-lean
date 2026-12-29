import CriticalFK.P1098Plan
import CriticalFK.P1135
import CriticalFK.P1136
import CriticalFK.P1137Main

/-! The plan P1098 with all its pieces put in. -/

theorem CriticalFK.P1098.Gap3_of :
    CriticalFK.P1020.Gap3 :=
  (@CriticalFK.P1098.Gap3_plan CriticalFK.P1135.Gap1_of CriticalFK.P1136.Gap2_of CriticalFK.P1137.Gap3_of)
