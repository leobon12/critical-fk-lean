import CriticalFK.P1319Plan
import CriticalFK.P1367Rate
import CriticalFK.P1368
import CriticalFK.P1369
import CriticalFK.P1370Side

/-! The plan P1319 with all its pieces put in. -/

theorem CriticalFK.P1319.Gap4_of :
    CriticalFK.P1246.Gap4 :=
  (@CriticalFK.P1319.Gap4_plan CriticalFK.P1367.Gap1_of CriticalFK.P1368.Gap2_of CriticalFK.P1369.Gap3_of CriticalFK.P1370.Gap4_of)
