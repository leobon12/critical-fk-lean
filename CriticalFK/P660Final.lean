import CriticalFK.P1172Final
import CriticalFK.P1175Final
import CriticalFK.P1176
import CriticalFK.P1177Final
import CriticalFK.P1178Final
import CriticalFK.P1179Final
import CriticalFK.P660Plan

/-! The plan P660 with all its pieces put in. -/

theorem CriticalFK.P660.PairPlacement_of
    (h1 : CriticalFK.S48.FanTheorem)
    (h2 : CriticalFK.S48.FanMesh) :
    CriticalFK.S48.PairPlacement :=
  (@CriticalFK.P660.PairPlacement_plan h1 h2 (@CriticalFK.P1172.Gap1_of h2) (@CriticalFK.P1172.Gap2_of h2) (@CriticalFK.P1172.Gap3_of h2) CriticalFK.P1175.Gap4_of CriticalFK.P1176.Gap5_of CriticalFK.P1177.Gap6_of CriticalFK.P1178.Gap7_of (@CriticalFK.P1179.Gap8_of h2))
