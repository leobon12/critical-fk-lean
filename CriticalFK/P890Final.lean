import CriticalFK.P1049
import CriticalFK.P1050
import CriticalFK.P890Plan

/-! The plan P890 with all its pieces put in. -/

theorem CriticalFK.P890.Gap3_of :
    CriticalFK.P719.Gap3 :=
  (@CriticalFK.P890.Gap3_plan CriticalFK.P1049.Gap1_of CriticalFK.P1050.Gap2_of)
