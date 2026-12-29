import CriticalFK.P1175Plan
import CriticalFK.P1350
import CriticalFK.P1351
import CriticalFK.P1352

/-! The plan P1175 with all its pieces put in. -/

theorem CriticalFK.P1175.Gap4_of :
    CriticalFK.P660.Gap4 :=
  (@CriticalFK.P1175.Gap4_plan CriticalFK.P1350.Gap1_of CriticalFK.P1351.Gap2_of CriticalFK.P1352.Gap3_of)
