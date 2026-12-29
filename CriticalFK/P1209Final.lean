import CriticalFK.P1209Plan
import CriticalFK.P1249
import CriticalFK.P1250
import CriticalFK.P1251
import CriticalFK.P1252

/-! The plan P1209 with all its pieces put in. -/

theorem CriticalFK.P1209.Gap5_of :
    CriticalFK.P1065.Gap5 :=
  (@CriticalFK.P1209.Gap5_plan CriticalFK.P1249.Gap1_of CriticalFK.P1250.Gap2_of CriticalFK.P1251.Gap3_of CriticalFK.P1252.Gap4_of)
