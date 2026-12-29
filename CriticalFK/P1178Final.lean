import CriticalFK.P1178Plan
import CriticalFK.P1379
import CriticalFK.P1380
import CriticalFK.P1381

/-! The plan P1178 with all its pieces put in. -/

theorem CriticalFK.P1178.Gap7_of :
    CriticalFK.P660.Gap7 :=
  (@CriticalFK.P1178.Gap7_plan CriticalFK.P1379.Gap1_of CriticalFK.P1380.Gap2_of CriticalFK.P1381.Gap3_of)
