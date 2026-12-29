import CriticalFK.P1587Plan
import CriticalFK.P1539
import CriticalFK.P1540
import CriticalFK.P1468
import CriticalFK.P1469

/-! The reader for whole disks of a pair of surfaces (`P1432.Gap2`): the pieces of `P867` and `P599` put in. -/

theorem CriticalFK.P1587.Gap2_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hE : CriticalFK.I01.PrimaryExtractionExists) (hM : CriticalFK.I01.MosaicLimitsExist)
    (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1432.Gap2 :=
  CriticalFK.P1587.Gap2_plan (CriticalFK.P1539.Gap2_of hT hF) (CriticalFK.P1540.Gap3_of hT hF hE hM)
    (CriticalFK.P1468.Gap1_of hT hF) (CriticalFK.P1469.Gap2_of hT hF) hT hF hC h9

#print axioms CriticalFK.P1587.Gap2_of
