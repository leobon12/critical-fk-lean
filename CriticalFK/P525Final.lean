import CriticalFK.P1437
import CriticalFK.P1438
import CriticalFK.P1439
import CriticalFK.P525Plan

/-! The plan P525 with all its pieces put in. -/

theorem CriticalFK.P525.U10_10_circuits_of
    (h1 : CriticalFK.I01.P8_5)
    (h2 : CriticalFK.S02.C2_15)
    (h3 : CriticalFK.S02.P2_16) :
    CriticalFK.I01.U10_10_circuits :=
  (@CriticalFK.P525.U10_10_circuits_plan CriticalFK.P1437.Gap4_of CriticalFK.P1438.Gap5_of CriticalFK.P1439.Gap6_of h1 h2 h3)
