import CriticalFK.P1331Plan
import CriticalFK.P1505
import CriticalFK.P1506
import CriticalFK.P1507

/-! The plan P1331 with all its pieces put in. -/

theorem CriticalFK.P1331.Gap2_of
    (h1 : CriticalFK.I01.BlockReadoutBorel) :
    CriticalFK.P1297.Gap2 :=
  (@CriticalFK.P1331.Gap2_plan h1 (@CriticalFK.P1505.Gap1_of h1) (@CriticalFK.P1506.Gap2_of h1) CriticalFK.P1507.Gap3_of)
