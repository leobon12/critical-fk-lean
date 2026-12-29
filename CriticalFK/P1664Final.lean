import CriticalFK.P1664Plan
import CriticalFK.P1713
import CriticalFK.P1714
import CriticalFK.P1715
import CriticalFK.P1716

/-! The plan P1664 with all its pieces put in. -/

theorem CriticalFK.P1664.Gap4_of :
    CriticalFK.P967.Gap4 :=
  (@CriticalFK.P1664.Gap4_plan CriticalFK.P1713.Gap1_of CriticalFK.P1714.Gap2_of CriticalFK.P1715.Gap3_of CriticalFK.P1716.Gap4_of)
