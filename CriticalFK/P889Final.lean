import CriticalFK.P1007
import CriticalFK.P1008Final
import CriticalFK.P1009
import CriticalFK.P889Plan

/-! The plan P889 with all its pieces put in. -/

theorem CriticalFK.P889.Gap2_of :
    CriticalFK.P719.Gap2 :=
  (@CriticalFK.P889.Gap2_plan CriticalFK.P1007.Gap1_of CriticalFK.P1008.Gap2_of CriticalFK.P1009.Gap3_of)
