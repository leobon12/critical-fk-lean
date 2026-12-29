import CriticalFK.P2119Plan
import CriticalFK.P2154
import CriticalFK.P2155Main
import CriticalFK.P2156Same
import CriticalFK.P2157
import CriticalFK.P2158
import CriticalFK.P2159

/-! The plan P2119 with all its pieces put in. -/

theorem CriticalFK.P2119.Gap2_of
    (h1 : CriticalFK.I01.ChartCutBorel)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1191.Gap2 :=
  (@CriticalFK.P2119.Gap2_plan CriticalFK.P2154.Gap1_of CriticalFK.P2155.Gap2_of CriticalFK.P2156.Gap3_of CriticalFK.P2157.Gap4_of CriticalFK.P2158.Gap5_of CriticalFK.P2159.Gap6_of h1 h2 h3)
