import CriticalFK.P1298Plan
import CriticalFK.P1426
import CriticalFK.P1427
import CriticalFK.P1428Main
import CriticalFK.P1429
import CriticalFK.P1430Density
import CriticalFK.P1431

/-! The plan P1298 with all its pieces put in. -/

theorem CriticalFK.P1298.Gap2_of
    (h1 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P563.Gap2 :=
  (@CriticalFK.P1298.Gap2_plan h1 CriticalFK.P1426.Gap1_of CriticalFK.P1427.Gap2_of CriticalFK.P1428.Gap3_of CriticalFK.P1429.Gap4_of CriticalFK.P1430.Gap5_of CriticalFK.P1431.Gap6_of)
