import CriticalFK.P1335Plan
import CriticalFK.P1777
import CriticalFK.P1778
import CriticalFK.P1779
import CriticalFK.P1780
import CriticalFK.P1781
import CriticalFK.P1782

/-! The plan P1335 with all its pieces put in. -/

theorem CriticalFK.P1335.Gap2_of :
    CriticalFK.P881.Gap2 :=
  (@CriticalFK.P1335.Gap2_plan CriticalFK.P1777.Gap1_of CriticalFK.P1778.Gap2_of CriticalFK.P1779.Gap3_of CriticalFK.P1780.Gap4_of CriticalFK.P1781.Gap5_of CriticalFK.P1782.Gap6_of)
