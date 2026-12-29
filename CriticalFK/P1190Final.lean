import CriticalFK.P1190Plan
import CriticalFK.P1564
import CriticalFK.P1565
import CriticalFK.P1566
import CriticalFK.P1567Main

/-! The plan P1190 with all its pieces put in. -/

theorem CriticalFK.P1190.Gap2_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P564.Gap2 :=
  (@CriticalFK.P1190.Gap2_plan CriticalFK.P1564.Gap1_of CriticalFK.P1565.Gap2_of CriticalFK.P1566.Gap3_of (@CriticalFK.P1567.Gap4_of h1 h2))
