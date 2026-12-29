import CriticalFK.P1172Plan
import CriticalFK.P1418
import CriticalFK.P1419Final
import CriticalFK.P1420

/-! The plan P1172 with all its pieces put in. -/

theorem CriticalFK.P1172.Gap1_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P660.Gap1 :=
  (@CriticalFK.P1172.Gap1_plan CriticalFK.P1418.Gap1_of CriticalFK.P1419.Gap2_of CriticalFK.P1420.Gap3_of h1)

theorem CriticalFK.P1172.Gap2_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P660.Gap2 :=
  (@CriticalFK.P1172.Gap2_plan CriticalFK.P1418.Gap1_of CriticalFK.P1419.Gap2_of CriticalFK.P1420.Gap3_of h1)

theorem CriticalFK.P1172.Gap3_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P660.Gap3 :=
  (@CriticalFK.P1172.Gap3_plan CriticalFK.P1418.Gap1_of CriticalFK.P1419.Gap2_of CriticalFK.P1420.Gap3_of h1)
