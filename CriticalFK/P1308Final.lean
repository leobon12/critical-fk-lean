import CriticalFK.P1308Plan
import CriticalFK.P1323Density
import CriticalFK.P1324
import CriticalFK.P1325
import CriticalFK.P1326
import CriticalFK.P1327

/-! The plan P1308 with all its pieces put in. -/

theorem CriticalFK.P1308.Gap5_of :
    CriticalFK.P1171.Gap5 :=
  (@CriticalFK.P1308.Gap5_plan CriticalFK.P1323.Gap1_of CriticalFK.P1324.Gap2_of CriticalFK.P1325.Gap3_of CriticalFK.P1326.Gap4_of CriticalFK.P1327.Gap5_of)
