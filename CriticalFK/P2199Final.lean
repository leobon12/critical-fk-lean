import CriticalFK.P2199Plan
import CriticalFK.P2237

/-! The plan P2199 with all its pieces put in. -/

theorem CriticalFK.P2199.Gap1_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.S02.T1_1)
    (h4 : CriticalFK.S08.P5_9) :
    CriticalFK.P2025.Gap1 :=
  (@CriticalFK.P2199.Gap1_plan (@CriticalFK.P2237.Gap1_of h1 h2) h1 h2 h3 h4)
