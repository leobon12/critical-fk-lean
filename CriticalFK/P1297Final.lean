import CriticalFK.P1297Plan
import CriticalFK.P1330Final
import CriticalFK.P1331Final
import CriticalFK.P1332Final
import CriticalFK.P1333

/-! The plan P1297 with all its pieces put in. -/

theorem CriticalFK.P1297.Gap1_of
    (h1 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P563.Gap1 :=
  (@CriticalFK.P1297.Gap1_plan h1 (@CriticalFK.P1330.Gap1_of h1) (@CriticalFK.P1331.Gap2_of h1) (@CriticalFK.P1332.Gap3_of h1) (@CriticalFK.P1333.Gap4_of h1))
