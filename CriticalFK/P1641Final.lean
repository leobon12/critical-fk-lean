import CriticalFK.P1641Plan
import CriticalFK.P1667
import CriticalFK.P1668
import CriticalFK.P1669
import CriticalFK.P1670
import CriticalFK.P1671
import CriticalFK.P1672
import CriticalFK.P1673

/-! The plan P1641 with all its pieces put in. -/

theorem CriticalFK.P1641.Gap5_of
    (h1 : CriticalFK.I01.MosaicLimitsExist)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.S08.P5_9)
    (h5 : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.P1599.Gap5 :=
  (@CriticalFK.P1641.Gap5_plan h1 h2 h3 CriticalFK.P1667.Gap1_of CriticalFK.P1668.Gap2_of CriticalFK.P1669.Gap3_of CriticalFK.P1670.Gap4_of CriticalFK.P1671.Gap5_of (@CriticalFK.P1672.Gap6_of h4) (@CriticalFK.P1673.Gap7_of h4 h5))
