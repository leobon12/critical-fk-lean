import CriticalFK.P614Plan
import CriticalFK.P860Tree
import CriticalFK.P861
import CriticalFK.P862
import CriticalFK.P863

/-! The plan P614 with all its pieces put in. -/

theorem CriticalFK.P614.LoopsRemovable_of
    (h1 : CriticalFK.S49.LoopNames)
    (h2 : CriticalFK.S43.WholePlaneLocalCoupling)
    (h3 : CriticalFK.S43.WholePlaneMobius)
    (h4 : CriticalFK.S43.WholePlane) :
    CriticalFK.S49.LoopsRemovable :=
  (@CriticalFK.P614.LoopsRemovable_plan CriticalFK.P860.Gap1_of CriticalFK.P861.Gap2_of CriticalFK.P862.Gap3_of CriticalFK.P863.Gap4_of h1 h2 h3 h4)
