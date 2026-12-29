import CriticalFK.P1377Plan
import CriticalFK.P1479
import CriticalFK.P1480
import CriticalFK.P1481

/-! The plan P1377 with all its pieces put in. -/

theorem CriticalFK.P1377.Gap4_of :
    CriticalFK.P1179.Gap4 :=
  (@CriticalFK.P1377.Gap4_plan CriticalFK.P1479.Gap1_of CriticalFK.P1480.Gap2_of CriticalFK.P1481.Gap3_of)
