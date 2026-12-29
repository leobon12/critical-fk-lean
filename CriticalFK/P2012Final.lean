import CriticalFK.P2012Plan
import CriticalFK.P2096
import CriticalFK.P2097
import CriticalFK.P2098
import CriticalFK.P2099Far
import CriticalFK.P2100
import CriticalFK.P2101
import CriticalFK.P2102

/-! The plan P2012 with all its pieces put in. -/

theorem CriticalFK.P2012.GapMainLimit_of :
    CriticalFK.P1491.GapMainLimit :=
  (@CriticalFK.P2012.GapMainLimit_plan CriticalFK.P2096.Gap1_of CriticalFK.P2097.Gap2_of CriticalFK.P2098.Gap3_of CriticalFK.P2099.Gap4_of CriticalFK.P2100.Gap5_of CriticalFK.P2101.Gap6_of CriticalFK.P2102.Gap7_of)
