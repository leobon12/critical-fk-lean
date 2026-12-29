import CriticalFK.P1072Plan
import CriticalFK.P1155
import CriticalFK.P1156Final

/-! The plan P1072 with all its pieces put in. -/

theorem CriticalFK.P1072.Gap2_of :
    CriticalFK.P1012.Gap2 :=
  (@CriticalFK.P1072.Gap2_plan CriticalFK.P1155.Gap1_of CriticalFK.P1156.Gap2_of)
