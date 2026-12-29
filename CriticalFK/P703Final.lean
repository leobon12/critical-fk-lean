import CriticalFK.P1382Own
import CriticalFK.P1383Final
import CriticalFK.P1384Final
import CriticalFK.P1385Final
import CriticalFK.P1386Final
import CriticalFK.P1387Main
import CriticalFK.P1388
import CriticalFK.P703Near
import CriticalFK.P703Rect

/-! The plan P703 with all its pieces put in. -/

theorem CriticalFK.P703.P8_5_surface_of
    (h1 : CriticalFK.I01.RawDecoratedRecoupling)
    (h2 : CriticalFK.S48.TreeExists)
    (h3 : CriticalFK.S48.FanTheorem)
    (h4 : CriticalFK.I01.C8_4b)
    (h5 : CriticalFK.I01.L8_2_similarity_actual)
    (h6 : CriticalFK.I01.FieldCompanionExtension)
    (h7 : CriticalFK.I01.CommonExtractionExists)
    (h8 : CriticalFK.I01.P8_5)
    (h9 : CriticalFK.I01.L7_26_actual)
    (h10 : CriticalFK.S02.CLE4SphereLaw)
    (h11 : CriticalFK.S08.P5_9)
    (h12 : CriticalFK.S10.P6_1)
    (h13 : CriticalFK.I01.WholeWallExhaustion)
    (h14 : CriticalFK.I01.SurfaceFamilyExists)
    (h15 : CriticalFK.I01.L7_27_actual) :
    CriticalFK.I01.P8_5_surface :=
  (@CriticalFK.P703.P8_5_surface_plan h1 (@CriticalFK.P1382.UnitRecoupling_of h2 h3) (@CriticalFK.P1383.Gap2_final h2 h3 h4 h5 h6) (@CriticalFK.P1384.Gap3_of h2 h3 h7 h8 h9 h10 h11 h12 h13) (@CriticalFK.P1385.Gap4_of h2 h3 h4 h5 h6) (@CriticalFK.P1386.Gap5_of h2 h3 h14 h15 h4 h5 h6) CriticalFK.P1387.Gap6_of CriticalFK.P1388.Gap7_of)
