import CriticalFK.P932Plan
import CriticalFK.P996Kernel
import CriticalFK.P997Close
import CriticalFK.P998

/-! The plan P932 with all its pieces put in. -/

theorem CriticalFK.P932.Gap6_of
    (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S44.Q13_trunk)
    (h3 : CriticalFK.S44.TourUnique)
    (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.P5_3) :
    CriticalFK.P474.Gap6 :=
  (@CriticalFK.P932.Gap6_plan h1 h2 h3 h4 h5 h6 CriticalFK.P996.Gap1_of CriticalFK.P997.Gap2_of CriticalFK.P998.Gap3_of)
