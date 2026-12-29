import CriticalFK.P1246Plan
import CriticalFK.P1316Final
import CriticalFK.P1317Final
import CriticalFK.P1318
import CriticalFK.P1319Final
import CriticalFK.P1320
import CriticalFK.P1321
import CriticalFK.P1322

/-! The plan P1246 with all its pieces put in. -/

theorem CriticalFK.P1246.Gap2_of :
    CriticalFK.P1225.Gap2 :=
  (@CriticalFK.P1246.Gap2_plan CriticalFK.P1316.Gap1_of CriticalFK.P1317.Gap2_of CriticalFK.P1318.Gap3_of CriticalFK.P1319.Gap4_of CriticalFK.P1320.Gap5_of CriticalFK.P1321.Gap6_of CriticalFK.P1322.Gap7_of)
