import CriticalFK.P1389
import CriticalFK.P1390
import CriticalFK.P1391
import CriticalFK.P1392
import CriticalFK.P1393
import CriticalFK.P1394
import CriticalFK.P1395
import CriticalFK.P1396
import CriticalFK.P575Plan

/-! The plan P575 with all its pieces put in. -/

theorem CriticalFK.P575.U10_3_aperture_actual_of
    (h1 : CriticalFK.I01.L10_12_passages)
    (h2 : CriticalFK.I01.L10_11)
    (h3 : CriticalFK.I01.U10_3_ring) :
    CriticalFK.I01.U10_3_aperture_actual :=
  (@CriticalFK.P575.U10_3_aperture_actual_plan CriticalFK.P1389.Gap1_of CriticalFK.P1390.Gap2_of CriticalFK.P1391.Gap3_of CriticalFK.P1392.Gap4_of h1 h2 h3)

theorem CriticalFK.P575.U10_3_interference_actual_of
    (h1 : CriticalFK.I01.U10_3_helpers_actual)
    (h2 : CriticalFK.I01.L10_11)
    (h3 : CriticalFK.I01.U10_3_ring)
    (h4 : CriticalFK.I01.L10_12_passages)
    (h5 : CriticalFK.I01.U10_3_aperture_actual)
    (h6 : CriticalFK.I01.U11_1_Separation)
    (h7 : CriticalFK.I01.U11_1_Consumption) :
    CriticalFK.I01.U10_3_interference_actual :=
  (@CriticalFK.P575.U10_3_interference_actual_plan CriticalFK.P1389.Gap1_of CriticalFK.P1393.Gap5_of CriticalFK.P1394.Gap6_of CriticalFK.P1395.Gap7_of CriticalFK.P1396.Gap8_of h1 h2 h3 h4 h5 h6 h7)
