import CriticalFK.P1179Plan
import CriticalFK.P1374
import CriticalFK.P1375Final
import CriticalFK.P1376
import CriticalFK.P1377Final
import CriticalFK.P1378

/-! The plan P1179 with all its pieces put in. -/

theorem CriticalFK.P1179.Gap8_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P660.Gap8 :=
  (@CriticalFK.P1179.Gap8_plan (@CriticalFK.P1374.Gap1_of h1) (@CriticalFK.P1375.Gap2_of h1) CriticalFK.P1376.Gap3_of CriticalFK.P1377.Gap4_of (@CriticalFK.P1378.Gap5_of h1))
