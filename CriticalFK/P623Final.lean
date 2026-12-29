import CriticalFK.P623Plan
import CriticalFK.P780Glue
import CriticalFK.P781
import CriticalFK.P782
import CriticalFK.P783
import CriticalFK.P784

/-! The plan P623 with all its pieces put in. -/

theorem CriticalFK.P623.E5_cut_of
    (h1 : CriticalFK.S43.WholePlane)
    (h2 : CriticalFK.S49.E5_pair)
    (h3 : CriticalFK.S49.E5_sphere)
    (h4 : CriticalFK.S49.E5_valid)
    (h5 : CriticalFK.S49.E3_area)
    (h6 : CriticalFK.S49.LoopNames)
    (h7 : CriticalFK.S43.WholePlaneMobius)
    (h8 : CriticalFK.S01.U2_4_Resampling) :
    CriticalFK.S49.E5_cut :=
  (@CriticalFK.P623.E5_cut_plan (@CriticalFK.P780.Gap1_of h1) CriticalFK.P781.Gap2_of (@CriticalFK.P782.Gap3_of h1) (@CriticalFK.P783.Gap4_of h1) h2 h3 h4 h5 h6 h7 h8)

theorem CriticalFK.P623.E5_identity_of
    (h1 : CriticalFK.S01.P2_9)
    (h2 : CriticalFK.S43.WholePlane)
    (h3 : CriticalFK.S43.WholePlaneMobius)
    (h4 : CriticalFK.S49.LoopNames) :
    CriticalFK.S49.E5_identity :=
  (@CriticalFK.P623.E5_identity_plan (@CriticalFK.P784.Gap5_of h1 h2 h3 h4))
