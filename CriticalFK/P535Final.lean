import CriticalFK.P535Budgets
import CriticalFK.P535Plan
import CriticalFK.P915
import CriticalFK.P916
import CriticalFK.P917
import CriticalFK.P918Capacity

/-! The plan P535 with all its pieces put in. -/

theorem CriticalFK.P535.VariationalMeasurability_repaired_of :
    CriticalFK.I01.VariationalMeasurability_repaired :=
  (@CriticalFK.P535.VariationalMeasurability_repaired_plan CriticalFK.P915.Gap1_of CriticalFK.P916.Gap2_of CriticalFK.P917.Gap3_of CriticalFK.P918.Gap4_of)
