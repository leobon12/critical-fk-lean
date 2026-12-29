import CriticalFK.P1397
import CriticalFK.P1398
import CriticalFK.P1399Main
import CriticalFK.P1400
import CriticalFK.P1401Gap5
import CriticalFK.P577Plan
import CriticalFK.P577Reading

/-! The plan P577 with all its pieces put in. -/

theorem CriticalFK.P577.L10_14_actual_of
    (h1 : CriticalFK.I01.U10_3_helpers_actual) :
    CriticalFK.I01.L10_14_actual :=
  (@CriticalFK.P577.L10_14_actual_plan CriticalFK.P1397.Gap1_of CriticalFK.P1398.Gap2_of CriticalFK.P1399.Gap3_of (@CriticalFK.P1400.Gap4_of h1) CriticalFK.P1401.Gap5_of)
