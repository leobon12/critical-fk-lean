import CriticalFK.P1037
import CriticalFK.P1038Main
import CriticalFK.P979Plan

/-! The plan P979 with all its pieces put in. -/

theorem CriticalFK.P979.Gap2_of :
    CriticalFK.P931.Gap2 :=
  (@CriticalFK.P979.Gap2_plan CriticalFK.P1037.Gap1_of CriticalFK.P1038.Gap2_of)
