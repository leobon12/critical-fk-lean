import CriticalFK.P1191Plan
import CriticalFK.P2118
import CriticalFK.P2119Final

/-! The plan P1191 with all its pieces put in. -/

theorem CriticalFK.P1191.Gap3_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.ChartCutBorel) :
    CriticalFK.P564.Gap3 :=
  (@CriticalFK.P1191.Gap3_plan (@CriticalFK.P2118.Gap1_of h1 h2) (@CriticalFK.P2119.Gap2_of h3 h1 h2))
