import CriticalFK.P1920Plan
import CriticalFK.P1971Final
import CriticalFK.P1972
import CriticalFK.P1973

/-! The plan P1920 with all its pieces put in. -/

theorem CriticalFK.P1920.Gap1_of :
    CriticalFK.H22.Gap1 :=
  (@CriticalFK.P1920.Gap1_plan CriticalFK.P1971.Gap1_of CriticalFK.P1972.Gap2_of CriticalFK.P1973.Gap3_of)
