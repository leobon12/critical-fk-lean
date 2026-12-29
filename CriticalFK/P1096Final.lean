import CriticalFK.P1096Plan
import CriticalFK.P1150Main
import CriticalFK.P1151
import CriticalFK.P1152

/-! The plan P1096 with all its pieces put in. -/

theorem CriticalFK.P1096.Gap1_of :
    CriticalFK.P1020.Gap1 :=
  (@CriticalFK.P1096.Gap1_plan CriticalFK.P1150.Gap1_of CriticalFK.P1151.Gap2_of CriticalFK.P1152.Gap3_of)
