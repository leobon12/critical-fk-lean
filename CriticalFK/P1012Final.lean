import CriticalFK.P1012Plan
import CriticalFK.P1071Final
import CriticalFK.P1072Final
import CriticalFK.P1073
import CriticalFK.P1074Final

/-! The plan P1012 with all its pieces put in. -/

theorem CriticalFK.P1012.Gap1_of :
    CriticalFK.P801.Gap1 :=
  (@CriticalFK.P1012.Gap1_plan CriticalFK.P1071.Gap1_of CriticalFK.P1072.Gap2_of CriticalFK.P1073.Gap3_of CriticalFK.P1074.Gap4_of)
