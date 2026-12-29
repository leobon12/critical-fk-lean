import CriticalFK.P891Plan
import CriticalFK.P991
import CriticalFK.P992
import CriticalFK.P993

/-! The plan P891 with all its pieces put in. -/

theorem CriticalFK.P891.Gap4_of :
    CriticalFK.P719.Gap4 :=
  (@CriticalFK.P891.Gap4_plan CriticalFK.P991.Gap1_of CriticalFK.P992.Gap2_of CriticalFK.P993.Gap3_of)
