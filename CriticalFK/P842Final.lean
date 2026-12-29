import CriticalFK.P842Plan
import CriticalFK.P955
import CriticalFK.P956
import CriticalFK.P957
import CriticalFK.P958Main

/-! The plan P842 with all its pieces put in. -/

theorem CriticalFK.P842.Gap5_of :
    CriticalFK.P657.Gap5 :=
  (@CriticalFK.P842.Gap5_plan CriticalFK.P955.Gap1_of CriticalFK.P956.Gap2_of CriticalFK.P957.Gap3_of CriticalFK.P958.Gap4_of)
