import CriticalFK.P1269
import CriticalFK.P1270Main
import CriticalFK.P1271Disk
import CriticalFK.P1272Final
import CriticalFK.P1273
import CriticalFK.P1274
import CriticalFK.P1275Series
import CriticalFK.P1276
import CriticalFK.P653Plan

/-! The plan P653 with all its pieces put in. -/

theorem CriticalFK.P653.FanPowers_of :
    CriticalFK.S48.FanPowers :=
  (@CriticalFK.P653.FanPowers_plan CriticalFK.P1269.Gap1_of CriticalFK.P1270.Gap2_of CriticalFK.P1271.Gap3_of CriticalFK.P1272.Gap4_of CriticalFK.P1273.Gap5_of CriticalFK.P1274.Gap6_of CriticalFK.P1275.Gap7_of CriticalFK.P1276.Gap8_of)
