import CriticalFK.P1317Plan
import CriticalFK.P1371
import CriticalFK.P1372
import CriticalFK.P1373

/-! The plan P1317 with all its pieces put in. -/

theorem CriticalFK.P1317.Gap2_of :
    CriticalFK.P1246.Gap2 :=
  (@CriticalFK.P1317.Gap2_plan CriticalFK.P1371.Gap1_of CriticalFK.P1372.Gap2_of CriticalFK.P1373.Gap3_of)
