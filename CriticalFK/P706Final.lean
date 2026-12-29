import CriticalFK.P706Metric
import CriticalFK.P706Plan
import CriticalFK.P868
import CriticalFK.P869Pole
import CriticalFK.P870Main
import CriticalFK.P871Gap4

/-! The plan P706 with all its pieces put in. -/

theorem CriticalFK.P706.WholeWallExhaustion_of
    (h1 : CriticalFK.S10.P6_1)
    (h2 : CriticalFK.S43.WholePlane)
    (h3 : CriticalFK.S43.WholePlaneMobius) :
    CriticalFK.I01.WholeWallExhaustion :=
  (@CriticalFK.P706.WholeWallExhaustion_plan CriticalFK.P868.Gap1_of CriticalFK.P869.Gap2_of CriticalFK.P870.Gap3_of CriticalFK.P871.Gap4_of h1 h2 h3)
