import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1599Own
import CriticalFK.P1600End
import CriticalFK.P1635
import CriticalFK.P542Plan
import CriticalFK.P542Shared

/-! The plan P542 with all its pieces put in. -/

theorem CriticalFK.P542.U8_5_raw_on_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.MosaicLimitsExist)
    (h4 : CriticalFK.S08.P5_9)
    (h5 : CriticalFK.S02.CLE4SphereLaw)
    (h6 : CriticalFK.I01.U8_5_advance_actual)
    (h7 : CriticalFK.I01.E8_1) :
    CriticalFK.I01.U8_5_raw_on :=
  (@CriticalFK.P542.U8_5_raw_on_plan (@CriticalFK.P1599.Gap1_of h1 h2 h3 h4 h5) (@CriticalFK.P1600.Gap2_of h1 h2) h6 h7)

theorem CriticalFK.P542.U8_5_volume_of
    (h1 : CriticalFK.S48.TreeExists)
    (h2 : CriticalFK.S48.FanTheorem)
    (h3 : CriticalFK.I01.SurfaceFamilyExists)
    (h4 : CriticalFK.I01.L7_27_actual)
    (h5 : CriticalFK.I01.C8_4b)
    (h6 : CriticalFK.I01.L8_2_similarity_actual)
    (h7 : CriticalFK.I01.FieldCompanionExtension)
    (h8 : CriticalFK.I01.U8_5_raw_on)
    (h9 : CriticalFK.I01.SpatialProfilesMeasurable) :
    CriticalFK.I01.U8_5_volume :=
  (@CriticalFK.P542.U8_5_volume_plan (@CriticalFK.P542.Gap3_of_shared (@CriticalFK.P1513.Gap1_of h1 h2) (@CriticalFK.P1514.Gap2_of h1 h2)) (@CriticalFK.P1635.Gap4_of h3 h4 h5 h6 h7) h8 h9)
