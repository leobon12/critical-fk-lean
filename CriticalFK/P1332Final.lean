import CriticalFK.P1332Plan
import CriticalFK.P1508
import CriticalFK.P1509

/-! The plan P1332 with all its pieces put in. -/

theorem CriticalFK.P1332.Gap3_of
    (h1 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P1297.Gap3 :=
  (@CriticalFK.P1332.Gap3_plan h1 (@CriticalFK.P1508.Gap1_of h1) (@CriticalFK.P1509.Gap2_of h1))
