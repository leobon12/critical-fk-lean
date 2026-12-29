import CriticalFK.P1020Plan
import CriticalFK.P1096Final
import CriticalFK.P1097Final
import CriticalFK.P1098Final
import CriticalFK.P1099

/-! The plan P1020 with all its pieces put in. -/

theorem CriticalFK.P1020.Gap5_of :
    CriticalFK.P801.Gap5 :=
  (@CriticalFK.P1020.Gap5_plan CriticalFK.P1096.Gap1_of CriticalFK.P1097.Gap2_of CriticalFK.P1098.Gap3_of CriticalFK.P1099.Gap4_of)
