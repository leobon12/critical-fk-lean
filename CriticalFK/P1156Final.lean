import CriticalFK.P1156Plan
import CriticalFK.P1234
import CriticalFK.P1235
import CriticalFK.P1236Shift
import CriticalFK.P1237
import CriticalFK.P1238
import CriticalFK.P1239

/-! The plan P1156 with all its pieces put in. -/

theorem CriticalFK.P1156.Gap2_of :
    CriticalFK.P1072.Gap2 :=
  (@CriticalFK.P1156.Gap2_plan CriticalFK.P1234.Gap1_of CriticalFK.P1235.Gap2_of CriticalFK.P1236.Gap3_of CriticalFK.P1237.Gap4_of CriticalFK.P1238.Gap5_of CriticalFK.P1239.Gap6_of)
