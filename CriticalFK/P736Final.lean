import CriticalFK.P1554Main
import CriticalFK.P1555Law
import CriticalFK.P1556
import CriticalFK.P736Plan

/-! The plan P736 with all its pieces put in. -/

theorem CriticalFK.P736.Gap3_of :
    CriticalFK.P221.Gap3 :=
  (@CriticalFK.P736.Gap3_plan CriticalFK.P1554.Gap1_of CriticalFK.P1555.Gap2_of CriticalFK.P1556.Gap3_of)
