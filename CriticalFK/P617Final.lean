import CriticalFK.P617Plan
import CriticalFK.P791
import CriticalFK.P792
import CriticalFK.P793
import CriticalFK.P794
import CriticalFK.P795
import CriticalFK.P796
import CriticalFK.P797

/-! The plan P617 with all its pieces put in. -/

theorem CriticalFK.P617.E3_inversion_of
    (h1 : CriticalFK.S49.E1_twoEnded)
    (h2 : CriticalFK.S43.WholePlaneMobius)
    (h3 : CriticalFK.S49.LoopNames) :
    CriticalFK.S49.E3_inversion :=
  (@CriticalFK.P617.E3_inversion_plan CriticalFK.P791.Gap1_of CriticalFK.P792.Gap2_of h1 h2 h3)

theorem CriticalFK.P617.E3_area_of
    (h1 : CriticalFK.S43.WholePlane)
    (h2 : CriticalFK.S43.WholePlaneLocalCoupling)
    (h3 : CriticalFK.S01.L2_5)
    (h4 : CriticalFK.S01.U2_5_NullSets) :
    CriticalFK.S49.E3_area :=
  (@CriticalFK.P793.E3_area_of h1 h2 h3 h4)

theorem CriticalFK.P617.E3_product_of
    (h1 : CriticalFK.S49.E4_chain)
    (h2 : CriticalFK.S49.E3_inversion)
    (h3 : CriticalFK.S49.E3_area)
    (h4 : CriticalFK.S49.E1_twoEnded)
    (h5 : CriticalFK.S49.E4_count)
    (h6 : CriticalFK.S49.E4_bound) :
    CriticalFK.S49.E3_product :=
  (@CriticalFK.P617.E3_product_plan CriticalFK.P794.Gap5_of (@CriticalFK.P795.Gap6_of h1) CriticalFK.P796.Gap7_of CriticalFK.P797.Gap8_of h2 h3 h4 h5 h6)
