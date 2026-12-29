import CriticalFK.P1375Plan
import CriticalFK.P1482
import CriticalFK.P1483
import CriticalFK.P1484

/-! The plan P1375 with all its pieces put in. -/

theorem CriticalFK.P1375.Gap2_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P1179.Gap2 :=
  (@CriticalFK.P1375.Gap2_plan h1 CriticalFK.P1482.Gap1_of CriticalFK.P1483.Gap2_of CriticalFK.P1484.Gap3_of)
