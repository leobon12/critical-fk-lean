import CriticalFK.P502Finite
import CriticalFK.P502Observations
import CriticalFK.P502Plan
import CriticalFK.P896Gap1
import CriticalFK.P897
import CriticalFK.P898
import CriticalFK.P899
import CriticalFK.P900
import CriticalFK.P901

/-! The plan P502 with all its pieces put in. -/

theorem CriticalFK.P502.PrimalReaders_of :
    CriticalFK.I01.PrimalReaders :=
  (@CriticalFK.P502.PrimalReaders_plan CriticalFK.P896.Gap1_of CriticalFK.P897.Gap2_of CriticalFK.P898.Gap3_of CriticalFK.P899.Gap4_of CriticalFK.P900.Gap5_of CriticalFK.P901.Gap6_of)
