import CriticalFK.P1029
import CriticalFK.P1030
import CriticalFK.P1031
import CriticalFK.P981Plan

/-! The plan P981 with all its pieces put in. -/

theorem CriticalFK.P981.Gap2_of
    (h1 : CriticalFK.S44.Q13_fresh) :
    CriticalFK.P933.Gap2 :=
  (@CriticalFK.P981.Gap2_plan CriticalFK.P1029.Gap1_of (@CriticalFK.P1030.Gap2_of h1) CriticalFK.P1031.Gap3_of)
