import CriticalFK.P1702Plan
import CriticalFK.P1728Main
import CriticalFK.P1729
import CriticalFK.P1730
import CriticalFK.P1731Main
import CriticalFK.P1732

/-! The plan P1702 with all its pieces put in. -/

theorem CriticalFK.P1702.Gap5_of
    (h1 : CriticalFK.S48.FanMesh) :
    CriticalFK.P1637.Gap5 :=
  (@CriticalFK.P1702.Gap5_plan h1 CriticalFK.P1728.Gap1_of CriticalFK.P1729.Gap2_of CriticalFK.P1730.Gap3_of CriticalFK.P1731.Gap4_of CriticalFK.P1732.Gap5_of)
