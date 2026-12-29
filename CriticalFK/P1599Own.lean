import CriticalFK.P1599Plan
import CriticalFK.P1640
import CriticalFK.P1641Final
import CriticalFK.P1642

/-! P1599: the piece `P557.Gap1` from its three finished parts (P1640, P1641, P1642). -/
theorem CriticalFK.P1599.Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hm : CriticalFK.I01.MosaicLimitsExist)
    (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P557.Gap1 :=
  CriticalFK.P1599.Gap1_plan (CriticalFK.P1640.Gap4_of hT hF hm) (CriticalFK.P1641.Gap5_of hm hT hF h9 hC) CriticalFK.P1642.Gap6_of
#print axioms CriticalFK.P1599.Gap1_of
