import CriticalFK.P2067Plan
import CriticalFK.P2135
import CriticalFK.P2136
import CriticalFK.P2137

/-! The plan P2067 with all its pieces put in. -/

theorem CriticalFK.P2067.Gap2_of
    (h1 : CriticalFK.I01.FieldInputMeasurable)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1995.Gap2 :=
  (@CriticalFK.P2067.Gap2_plan h1 h2 h3 (@CriticalFK.P2135.Gap1_of h2 h3) (@CriticalFK.P2136.Gap2_of h2 h3) (@CriticalFK.P2137.Gap3_of h2 h3))
