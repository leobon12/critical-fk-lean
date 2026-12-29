import CriticalFK.P1302Final
import CriticalFK.P1303
import CriticalFK.P563Plan

/-! The exhaustion step of Lemma 7.4 for the actual charts: both pieces of the plan are proved (P1302, P1303); the density and the joint law stand as named steps. -/

theorem CriticalFK.P563.U7_4_exhaustion_actual_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.BlockReadoutBorel)
    (hd : CriticalFK.I01.U7_4_density_actual)
    (hj : CriticalFK.I01.U7_4_joint_actual) :
    CriticalFK.I01.U7_4_exhaustion_actual :=
  CriticalFK.P563.U7_4_exhaustion_actual_plan (CriticalFK.P1302.Gap6_of h1 h2 h3) CriticalFK.P1303.Gap7_of hd hj

#print axioms CriticalFK.P563.U7_4_exhaustion_actual_of
