import CriticalFK.P1074Plan
import CriticalFK.P1128Transfer
import CriticalFK.P1129Rigidity
import CriticalFK.P1130
import CriticalFK.P1131

/-! The plan P1074 with all its pieces put in. -/

theorem CriticalFK.P1074.Gap4_of :
    CriticalFK.P1012.Gap4 :=
  (@CriticalFK.P1074.Gap4_plan CriticalFK.P1128.Gap1_of CriticalFK.P1129.Gap2_of CriticalFK.P1130.Gap3_of CriticalFK.P1131.Gap4_of)
