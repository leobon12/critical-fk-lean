import CriticalFK.P1330Plan
import CriticalFK.P1495
import CriticalFK.P1496
import CriticalFK.P1497

/-! The plan P1330 with all its pieces put in. -/

theorem CriticalFK.P1330.Gap1_of
    (h1 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P1297.Gap1 :=
  (@CriticalFK.P1330.Gap1_plan h1 (@CriticalFK.P1495.Gap1_of h1) (@CriticalFK.P1496.Gap2_of h1) (@CriticalFK.P1497.Gap3_of h1))
