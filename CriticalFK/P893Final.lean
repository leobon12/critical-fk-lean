import CriticalFK.P893Plan
import CriticalFK.P994
import CriticalFK.P995Outline

/-! The plan P893 with all its pieces put in. -/

theorem CriticalFK.P893.Gap2_of :
    CriticalFK.P721.Gap2 :=
  (@CriticalFK.P893.Gap2_plan CriticalFK.P994.Gap1_of CriticalFK.P995.Gap2_of)
