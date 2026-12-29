import CriticalFK.P1086Plan
import CriticalFK.P1138
import CriticalFK.P1139
import CriticalFK.P1140Final

/-! The plan P1086 with all its pieces put in. -/

theorem CriticalFK.P1086.Gap4_of :
    CriticalFK.P1024.Gap4 :=
  (@CriticalFK.P1086.Gap4_plan CriticalFK.P1138.Gap1_of CriticalFK.P1139.Gap2_of CriticalFK.P1140.Gap3_of)
