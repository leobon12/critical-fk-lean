import CriticalFK.P557Plan
import CriticalFK.P1599Own
import CriticalFK.P1600End

theorem CriticalFK.P557.RawRecordExtraction_repaired_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem)
    (hm : CriticalFK.I01.MosaicLimitsExist) (h9 : CriticalFK.S08.P5_9) (hC : CriticalFK.S02.CLE4SphereLaw) :
    CriticalFK.I01.RawRecordExtraction_repaired :=
  CriticalFK.P557.RawRecordExtraction_repaired_plan (CriticalFK.P1599.Gap1_of hT hF hm h9 hC) (CriticalFK.P1600.Gap2_of hT hF)
#print axioms CriticalFK.P557.RawRecordExtraction_repaired_of
