import CriticalFK.P1700Plan
import CriticalFK.P1710Graph
import CriticalFK.P1711Main
import CriticalFK.P1712

/-! The plan P1700 with all its pieces put in. -/

theorem CriticalFK.P1700.Gap3_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P1637.Gap3 :=
  (@CriticalFK.P1700.Gap3_plan h1 CriticalFK.P1710.Gap1_of CriticalFK.P1711.Gap2_of CriticalFK.P1712.Gap3_of)
