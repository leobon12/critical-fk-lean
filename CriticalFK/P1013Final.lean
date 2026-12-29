import CriticalFK.P1013Plan
import CriticalFK.P1075Final
import CriticalFK.P1076Final
import CriticalFK.P1077Final
import CriticalFK.P1078Final
import CriticalFK.P1079Final

/-! The plan P1013 with all its pieces put in. -/

theorem CriticalFK.P1013.Gap10_of
    (h1 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P801.Gap10 :=
  (@CriticalFK.P1013.Gap10_of_plan (@CriticalFK.P1075.Gap1_of h1) CriticalFK.P1076.Gap2_of CriticalFK.P1077.Gap3_of CriticalFK.P1078.Gap4_of CriticalFK.P1079.Gap5_of)
