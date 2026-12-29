import CriticalFK.P657Plan
import CriticalFK.P798Final
import CriticalFK.P799Final
import CriticalFK.P800Final
import CriticalFK.P804
import CriticalFK.P841
import CriticalFK.P842Final
import CriticalFK.P843

/-! The plan P657 with all its pieces put in. -/

theorem CriticalFK.P657.FanBranch_of :
    CriticalFK.S48.FanBranch :=
  (@CriticalFK.P657.FanBranch_plan CriticalFK.P798.Gap1_of CriticalFK.P799.Gap2_of CriticalFK.P800.Gap3_of CriticalFK.P841.Gap4_of CriticalFK.P842.Gap5_of CriticalFK.P843.Gap6_of CriticalFK.P804.Gap7_of)
