import CriticalFK.P799Plan
import CriticalFK.P950
import CriticalFK.P951

/-! The plan P799 with all its pieces put in. -/

theorem CriticalFK.P799.Gap2_of :
    CriticalFK.P657.Gap2 :=
  (@CriticalFK.P799.Gap2_plan CriticalFK.P950.Gap1_of CriticalFK.P951.Gap2_of)
