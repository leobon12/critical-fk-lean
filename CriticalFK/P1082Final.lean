import CriticalFK.P1082Plan
import CriticalFK.P1123Baire
import CriticalFK.P1124

/-! The plan P1082 with all its pieces put in. -/

theorem CriticalFK.P1082.Gap3_of :
    CriticalFK.P1014.Gap3 :=
  (@CriticalFK.P1082.Gap3_plan CriticalFK.P1123.Gap1_of CriticalFK.P1124.Gap2_of)
