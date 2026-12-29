import CriticalFK.P1034Dil
import CriticalFK.P1035
import CriticalFK.P1036Cover
import CriticalFK.P988Plan

/-! The plan P988 with all its pieces put in. -/

theorem CriticalFK.P988.Gap5_of :
    CriticalFK.P609.Gap5 :=
  (@CriticalFK.P988.Gap5_of_plan CriticalFK.P1034.Gap1_of CriticalFK.P1035.Gap2_of CriticalFK.P1036.Gap3_of)
