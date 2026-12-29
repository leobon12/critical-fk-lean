import CriticalFK.P1022Plan
import CriticalFK.P1092Final
import CriticalFK.P1093
import CriticalFK.P38StoppedInradius
import CriticalFK.P38StoppedOutradius

/-! The plan P1022 with all its pieces put in. -/

theorem CriticalFK.P1022.Gap7_of :
    CriticalFK.P801.Gap7 :=
  (@CriticalFK.P1022.Gap7_plan CriticalFK.P1092.Gap1_of CriticalFK.P1093.Gap2_of CriticalFK.P38.Gap3_of CriticalFK.P38.Gap4_of)
