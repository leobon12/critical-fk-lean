import CriticalFK.P1008Plan
import CriticalFK.P1104
import CriticalFK.P1105

/-! The plan P1008 with all its pieces put in. -/

theorem CriticalFK.P1008.Gap2_of :
    CriticalFK.P889.Gap2 :=
  (@CriticalFK.P1008.Gap2_plan CriticalFK.P1104.Gap1_of CriticalFK.P1105.Gap2_of)
