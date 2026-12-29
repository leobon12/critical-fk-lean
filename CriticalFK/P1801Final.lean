import CriticalFK.P1801Plan
import CriticalFK.P1883
import CriticalFK.P1884
import CriticalFK.P1885Final
import CriticalFK.P1886

/-! The plan P1801 with all its pieces put in. -/

theorem CriticalFK.P1801.Gap5_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1629.Gap5 :=
  (@CriticalFK.P1801.Gap5_plan h1 h2 CriticalFK.P1883.Gap1_of CriticalFK.P1884.Gap2_of (@CriticalFK.P1885.Gap3_of h1 h2) (@CriticalFK.P1886.Gap4_of h1 h2))
