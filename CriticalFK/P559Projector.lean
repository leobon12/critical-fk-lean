import CriticalFK.P559Plan
import CriticalFK.P1293Close
import CriticalFK.P1296Factor
import CriticalFK.P1825Close

/-! Lemma 7.15, the projector: the plan of P559 with all its pieces. -/
theorem CriticalFK.P559.L7_15_projector_exists_actual_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hs : CriticalFK.I01.L7_15_stabilization_actual) (hd : CriticalFK.I01.L7_15_dense_actual)
    (hv : CriticalFK.I01.L7_15_volume_actual) (ha : CriticalFK.S09.P5_17) : CriticalFK.I01.L7_15_projector_exists_actual :=
  CriticalFK.P559.L7_15_projector_exists_actual_plan (CriticalFK.P1293.Gap5_of h1 h3) (CriticalFK.P1825.Gap6_of h1 h3)
    (CriticalFK.P1825.Gap7_of h1 h3) CriticalFK.P1296.Gap8_of hs hd hv ha
#print axioms CriticalFK.P559.L7_15_projector_exists_actual_of
