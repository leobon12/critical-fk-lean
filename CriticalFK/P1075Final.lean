import CriticalFK.P1075Plan
import CriticalFK.P1112SideLaw
import CriticalFK.P1113
import CriticalFK.P1114

/-! The plan P1075 with all its pieces put in. -/

theorem CriticalFK.P1075.Gap1_of
    (h1 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P1013.Gap1 :=
  (@CriticalFK.P1075.Gap1_of_plan CriticalFK.P1112.Gap1_of CriticalFK.P1113.Gap2_of (@CriticalFK.P1114.Gap3_of h1))
