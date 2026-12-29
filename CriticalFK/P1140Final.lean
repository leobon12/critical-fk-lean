import CriticalFK.P1140Plan
import CriticalFK.P1199Final
import CriticalFK.P1200
import CriticalFK.P1201
import CriticalFK.P1202Main
import CriticalFK.P1203Main
import CriticalFK.P1204

/-! The plan P1140 with all its pieces put in. -/

theorem CriticalFK.P1140.Gap3_of :
    CriticalFK.P1086.Gap3 :=
  (@CriticalFK.P1140.Gap3_plan CriticalFK.P1199.Gap1_of CriticalFK.P1200.Gap2_of CriticalFK.P1201.Gap3_of CriticalFK.P1202.Gap4_of CriticalFK.P1203.Gap5_of CriticalFK.P1204.Gap6_of)
