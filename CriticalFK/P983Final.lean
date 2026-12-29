import CriticalFK.P1042Close
import CriticalFK.P1043
import CriticalFK.P1044
import CriticalFK.P983Plan

/-! The plan P983 with all its pieces put in. -/

theorem CriticalFK.P983.Gap4_of
    (h1 : CriticalFK.S44.Q13_fresh) :
    CriticalFK.P933.Gap4 :=
  (@CriticalFK.P983.Gap4_plan CriticalFK.P1042.Gap1_of (@CriticalFK.P1043.Gap2_of h1) (@CriticalFK.P1044.Gap3_of h1))
