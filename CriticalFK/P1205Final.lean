import CriticalFK.P1205Plan
import CriticalFK.P1277Main
import CriticalFK.P1278Main
import CriticalFK.P1279Main
import CriticalFK.P1280Final

/-! The plan P1205 with all its pieces put in. -/

theorem CriticalFK.P1205.Gap1_of :
    CriticalFK.P1065.Gap1 :=
  (@CriticalFK.P1205.Gap1_plan CriticalFK.P1277.Gap1_of CriticalFK.P1278.Gap2_of CriticalFK.P1279.Gap3_of CriticalFK.P1280.Gap4_of)
