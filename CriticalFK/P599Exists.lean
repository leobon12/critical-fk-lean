import CriticalFK.P1599Plan
import CriticalFK.P1637Final
import CriticalFK.P1640
import CriticalFK.P1600End

/-! Countably many surfaces over one input: one supply for all sizes (P1637, P1640), then the recoupling of a family (P1600). -/
theorem CriticalFK.P599.SurfaceFamilyExists_closed (h1 : CriticalFK.I01.FiniteFanRealization) (h2 : CriticalFK.S48.FanMesh)
    (h3 : CriticalFK.S48.TreeExists) (h4 : CriticalFK.S48.FanExists) (h5 : CriticalFK.S48.FanTheorem)
    (h6 : CriticalFK.I01.MosaicLimitsExist) (h7 : CriticalFK.S08.P5_9) (h8 : CriticalFK.S48.LengthAgreement)
    (h9 : CriticalFK.S02.CLE4SphereLaw) (hR : CriticalFK.H18.RealizedExists) : CriticalFK.I01.SurfaceFamilyExists :=
  CriticalFK.P1599.SurfaceFamilyExists_plan (CriticalFK.P1637.Gap1_of h1 h2 h3 h4 h5 h6 h7 h8 h9 hR)
    (CriticalFK.P1640.Gap4_of h3 h5 h6) (CriticalFK.P1600.Gap2_of h3 h5)
#print axioms CriticalFK.P599.SurfaceFamilyExists_closed
