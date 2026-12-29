import CriticalFK.P798Plan
import CriticalFK.P952
import CriticalFK.P953Law
import CriticalFK.P954Gap3

/-! The plan P798 with all its pieces put in. -/

theorem CriticalFK.P798.Gap1_of :
    CriticalFK.P657.Gap1 :=
  (@CriticalFK.P798.Gap1_plan CriticalFK.P952.Gap1_of CriticalFK.P953.Gap2_of CriticalFK.P954.Gap3_of)
