import CriticalFK.P1010Main
import CriticalFK.P1011Escape
import CriticalFK.P971Plan

/-! The plan P971 with all its pieces put in. -/

theorem CriticalFK.P971.Gap2_of :
    CriticalFK.P929.Gap2 :=
  (@CriticalFK.P971.Gap2_of_plan CriticalFK.P1010.Gap1_of CriticalFK.P1011.Gap2_of)
