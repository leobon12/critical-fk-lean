import CriticalFK.P595Closed
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S08StatementsPalm
import CriticalFK.S02StatementsFinal
import CriticalFK.P2175
import CriticalFK.P1621Close
import CriticalFK.K20Base
import CriticalFK.I01StatementsActualFields
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsField
import CriticalFK.S10StatementsReconstruction
import CriticalFK.S44StatementsField
import CriticalFK.S10StatementsEnergy
import CriticalFK.P1990Final
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.S44StatementsNodes
import CriticalFK.P1991
import CriticalFK.S44StatementsLine
import CriticalFK.P1992Last
import CriticalFK.P1993Final
import CriticalFK.I01StatementsCoupling
import CriticalFK.P2067Charts
import CriticalFK.P1995Final
import CriticalFK.P1995Rel
import CriticalFK.P2078Limits
import CriticalFK.P2079
import CriticalFK.P2080
import CriticalFK.P2081
import CriticalFK.P2082
import CriticalFK.K16Bridges
import CriticalFK.P1997Final
import CriticalFK.S43Statements
import CriticalFK.P2023Final
import CriticalFK.P2024Final
import CriticalFK.P2025Final
import CriticalFK.P1771
import CriticalFK.P1998Plan
import CriticalFK.I01StatementsActualCharts
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.I01StatementsActualSpatial
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.I01StatementsActualDensity
import CriticalFK.K20Kernels
import CriticalFK.P1627
import CriticalFK.P2044
import CriticalFK.P2046Final
import CriticalFK.P2047
import CriticalFK.P2048
import CriticalFK.P2049
import CriticalFK.P2130
import CriticalFK.P2051Final
import CriticalFK.P1856Plan
import CriticalFK.P2053
import CriticalFK.P2045
import CriticalFK.P1998Use

/-! P701: closing of I01.U8_2_conversion_actual. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P701.U8_2_of
    (s1 : CriticalFK.I01.BlockReadoutBorel) (s2 : CriticalFK.I01.ChartsFromInput) (s3 : CriticalFK.I01.CompletionLimitExists)
    (s4 : CriticalFK.I01.E7_2_embedded_actual) (s5 : CriticalFK.I01.FieldInputMeasurable) (s6 : CriticalFK.I01.L7_15_dense_actual)
    (s7 : CriticalFK.I01.L7_15_readers) (s8 : CriticalFK.I01.L7_16_actual) (s9 : CriticalFK.I01.L7_21_actual) (s10 : CriticalFK.I01.MosaicLimitsExist)
    (s11 : CriticalFK.I01.PrimaryExtractionExists) (s12 : CriticalFK.I01.SurfaceBlockExtractionExists) (s13 : CriticalFK.I01.SurfaceFamilyExists)
    (s14 : CriticalFK.I01.U7_4_factorization_actual) (s15 : CriticalFK.I01.WholeWallExhaustion) (s16 : CriticalFK.S02.CLE4SphereLaw)
    (s17 : CriticalFK.S02.T1_1) (s18 : CriticalFK.S07.P5_3_complete) (s19 : CriticalFK.S07.P5_7_repaired) (s20 : CriticalFK.S07.P5_7a)
    (s21 : CriticalFK.S08.P5_9) (s22 : CriticalFK.S10.L6_8) (s23 : CriticalFK.S10.P5_7_line) (s24 : CriticalFK.S10.P6_1) (s25 : CriticalFK.S10.U6_1a)
    (s26 : CriticalFK.S10.U6_1a_signs) (s27 : CriticalFK.S10.U6_1c_disk) (s28 : CriticalFK.S10.U6_1c_removal) (s29 : CriticalFK.S43.WholePlane)
    (s30 : CriticalFK.S43.WholePlaneMobius) (s31 : CriticalFK.S44.CritMap_exists) (s32 : CriticalFK.S44.CriticalReadout_measurable)
    (s33 : CriticalFK.S44.LabelInput_critical) (s34 : CriticalFK.S44.P5_3) (s35 : CriticalFK.S44.P5_3_mixed) (s36 : CriticalFK.S44.P5_7_line)
    (s37 : CriticalFK.S44.P5_7a) (s38 : CriticalFK.S44.Q13_chart) (s39 : CriticalFK.S44.Q13_dense) (s40 : CriticalFK.S44.Q13_fork)
    (s41 : CriticalFK.S44.Q13_fresh) (s42 : CriticalFK.S44.Q13_loops) (s43 : CriticalFK.S44.Q13_meet) (s44 : CriticalFK.S44.Q13_transport)
    (s45 : CriticalFK.S44.Q13_trunk) (s46 : CriticalFK.S44.Q16_curve) (s47 : CriticalFK.S44.Q17_clock) (s48 : CriticalFK.S44.Q17_law)
    (s49 : CriticalFK.S44.R_jumpNodes) (s50 : CriticalFK.S48.FanTheorem) (s51 : CriticalFK.S48.TreeExists) :
    CriticalFK.I01.U8_2_conversion_actual := by
  have a1 : CriticalFK.P1622.StandardBlocks := CriticalFK.P2175.StandardBlocks_of s51 s50 s21 s16
  have a2 : CriticalFK.P1621.PairReaders := CriticalFK.P1621.PairReaders_of s51 s50 s17 s16 s21
  have a3 : CriticalFK.P1622.Installed := CriticalFK.K20.installed_twins
  have a4 : CriticalFK.P1860.CutInputs := CriticalFK.K20.cutInputs s18 s34 s19 s35 s39 s47
  have a5 : CriticalFK.P1998.SharedMoves := CriticalFK.P1990.Gap4_of s16 s24 s25 s26 s27 s28 s21 s38 s41 s44 s31 s45 s42 s39 s22
  have a6 : CriticalFK.P1998.Gap5 := CriticalFK.P1991.Gap5_of s17 s16 s21 s24 s26 s23 s51 s50 s18 s19 s20 s34 s35 s39 s47 s48 s32 s40 s49 s41
  have a7 : CriticalFK.P1998.Gap6 := CriticalFK.P1992.Gap6_last s16 s17 s18 s19 s20 s21 s22 s23 s24 s26 s27 s28 s31 s32 s34 s35 s36 s37 s38 s39 s40 s41 s42 s43 s44 s45 s46 s47 s48 s49 s50 s51
  have a8 : CriticalFK.P1998.Gap7 := CriticalFK.P1993.Gap7_of s5 s51 s50 s16 s21 s24 s26 s36 s37 s18 s34 s19 s35 s39 s47 s40 s46 s48 s23 s32 s49 s41 s22 s20 s27 s28 s17 s18 s26
  have a9 : CriticalFK.P2067.ChartsNormal := CriticalFK.P2067.ChartsNormal_of s51 s50 s11 s10
  have a10 : CriticalFK.P1995.WiredTwins := CriticalFK.P1995.WiredTwins_of s5 s51 s50 s17 s21 s18 s34 s19 s35 s39 s47 s16 s24 s26 s42 s43 s38 s41 s44 s31 s45 s18 s26 s11 s10
  have a11 : CriticalFK.P1995.RootedTwins := CriticalFK.P1995.rooted_of_wired a10
  have a12 : CriticalFK.P1996.Gap1 := CriticalFK.P2078.Gap1_of s51 s50
  have a13 : CriticalFK.P1996.Gap2 := CriticalFK.P2079.Gap2_of s51 s50 s17 s21
  have a14 : CriticalFK.P1996.Gap3 := CriticalFK.P2080.Gap3_of s51 s50 s17 s21
  have a15 : CriticalFK.P1996.Gap4 := CriticalFK.P2081.Gap4_of s17 s16 s21 s24 s26 s51 s50 s18 s34 s19 s35 s39 s47 s42 s43 s38 s41 s44 s31 s45
  have a16 : CriticalFK.P1996.Gap5 := CriticalFK.P2082.Gap5_of s17 s16 s21 s24 s26 s51 s50 s18 s34 s19 s35 s39 s47
  have a17 : CriticalFK.P1998.MovedPlaces := CriticalFK.K16.Gap9_plan s5 s51 s50 a12 a13 a14 a15 a16
  have a18 : CriticalFK.P1998.MovedNames := CriticalFK.P1997.Gap10_of s5 s51 s50 s17 s21
  have a19 : CriticalFK.P1622.TwinBalls := CriticalFK.K20.TwinBalls_of s5 a4 a5 a6 a7 a8 a9 a11 a17 a18
  have a20 : CriticalFK.P1998.Gap1 := CriticalFK.P2023.Gap1_of s51 s50 s17 s16 s21 s24 s26 s18 s34 s19 s35 s39 s47 s29 s30
  have a21 : CriticalFK.P1998.Gap2 := CriticalFK.P2024.Gap2_of s34 s35 s33 s39 s47 s51 s50 s18 s19 s17 s21
  have a22 : CriticalFK.P1998.Gap3 := CriticalFK.P2025.Gap3_of s51 s50 s17 s21 s16 s24 s26 s18 s34 s19 s35 s39 s47 s48
  have a23 : CriticalFK.P1624.Gap3 := CriticalFK.P1771.Gap3_of s51 s50
  have a24 : CriticalFK.P1622.TwinEntries := CriticalFK.P1998.TwinEntries_plan a20 a21 a22 a23 s51 s50 s17 s21 s29 s30
  have a25 : CriticalFK.P1622.TwinKernels := CriticalFK.K20.TwinKernels_closed s51 s50 s6 s13 s12 s2 s7 s14 s1 s8 s3 s9 s4
  have a26 : CriticalFK.P701.ZoomPlane := CriticalFK.P1627.Gap8_of
  have a27 : CriticalFK.P1856.Gap1 := CriticalFK.P2044.Gap1_of
  have a28 : CriticalFK.P1856.Gap2 := CriticalFK.P2046.Gap2_of
  have a29 : CriticalFK.P1856.Gap3 := CriticalFK.P2047.Gap3_of
  have a30 : CriticalFK.P1856.Gap4 := CriticalFK.P2048.Gap4_of
  have a31 : CriticalFK.P1856.Gap5 := CriticalFK.P2049.Gap5_of s18 s34 s19 s35 s39 s47 s51 s50
  have a32 : CriticalFK.P1856.Gap6 := CriticalFK.P2130.Gap6_of
  have a33 : CriticalFK.P1856.Gap7 := CriticalFK.P2051.Gap7_of
  have a34 : CriticalFK.P1856.Gap9 := CriticalFK.P2053.Gap9_of
  have a35 : CriticalFK.P1856.Gap10 := CriticalFK.P2045.Gap10_of
  have a36 : CriticalFK.P701.MovingReadout := CriticalFK.P595.Gap9_closed s16 s17 s18 s19 s21 s34 s35 s39 s47 s50 s51
  exact CriticalFK.P1998.U8_2_of_twins a1 a2 a3 a19 a24 a25 a26 a36 s5 s16 s21 s24 s15

#print axioms CriticalFK.P701.U8_2_of
