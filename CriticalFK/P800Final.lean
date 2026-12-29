import CriticalFK.P800Plan
import CriticalFK.P959
import CriticalFK.P960Main
import CriticalFK.P961

/-! The plan P800 with all its pieces put in. -/

theorem CriticalFK.P800.Gap3_of :
    CriticalFK.P657.Gap3 :=
  (@CriticalFK.P800.Gap3_plan CriticalFK.P959.Gap1_of CriticalFK.P960.Gap2_of CriticalFK.P961.Gap3_of)
