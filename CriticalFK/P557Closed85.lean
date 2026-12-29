import CriticalFK.I01StatementsActualFields
import CriticalFK.S08StatementsPalm
import CriticalFK.P1601Main
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S02StatementsFinal
import CriticalFK.P2175
import CriticalFK.I01StatementsActualSpatial
import CriticalFK.I01StatementsCoupling
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.S10StatementsField
import CriticalFK.S10StatementsReconstruction
import CriticalFK.S10StatementsWalls
import CriticalFK.S44StatementsField
import CriticalFK.S44StatementsMap
import CriticalFK.P1546
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsContacts
import CriticalFK.S44StatementsNodes
import CriticalFK.P1548Final
import CriticalFK.P1551
import CriticalFK.S10StatementsFans
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.S10StatementsEnergy
import CriticalFK.P1552Final
import CriticalFK.P1553Close
import CriticalFK.S43Statements
import CriticalFK.P1998Final
import CriticalFK.I01StatementsActualCharts
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.I01StatementsActualDensity
import CriticalFK.K20Kernels
import CriticalFK.P1856Closed
import CriticalFK.P1809
import CriticalFK.P1894
import CriticalFK.P1895Final
import CriticalFK.P1896
import CriticalFK.P1897
import CriticalFK.P1898
import CriticalFK.P1621Close
import CriticalFK.S44StatementsLine
import CriticalFK.P2030Plan
import CriticalFK.P2030Final
import CriticalFK.P2031
import CriticalFK.P2032
import CriticalFK.P2067Charts
import CriticalFK.P1815
import CriticalFK.K20Base
import CriticalFK.I01StatementsChartCompiler
import CriticalFK.I01StatementsProjections
import CriticalFK.P1603
import CriticalFK.P1604
import CriticalFK.P1764
import CriticalFK.P557Advance

/-! P557: closing of I01.U8_5_advance_actual. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P557.U8_5_advance_of
    (s1 : CriticalFK.I01.BlockReadoutBorel) (s2 : CriticalFK.I01.ChartCutBorel) (s3 : CriticalFK.I01.ChartsFromInput)
    (s4 : CriticalFK.I01.CompletionLimitExists) (s5 : CriticalFK.I01.E7_2_embedded_actual) (s6 : CriticalFK.I01.FieldInputMeasurable)
    (s7 : CriticalFK.I01.FiniteChartCompilation) (s8 : CriticalFK.I01.L7_15_dense_actual) (s9 : CriticalFK.I01.L7_15_readers)
    (s10 : CriticalFK.I01.L7_16_actual) (s11 : CriticalFK.I01.L7_20_kernels_actual) (s12 : CriticalFK.I01.L7_20_readout_actual)
    (s13 : CriticalFK.I01.L7_21_actual) (s14 : CriticalFK.I01.MosaicLimitsExist) (s15 : CriticalFK.I01.PrimaryExtractionExists)
    (s16 : CriticalFK.I01.SurfaceBlockExtractionExists) (s17 : CriticalFK.I01.SurfaceFamilyExists) (s18 : CriticalFK.I01.U7_11a)
    (s19 : CriticalFK.I01.U7_4_factorization_actual) (s20 : CriticalFK.I01.WholeWallExhaustion) (s21 : CriticalFK.S02.CLE4SphereLaw)
    (s22 : CriticalFK.S02.T1_1) (s23 : CriticalFK.S07.P5_3_complete) (s24 : CriticalFK.S07.P5_7_repaired) (s25 : CriticalFK.S07.P5_7a)
    (s26 : CriticalFK.S08.P5_9) (s27 : CriticalFK.S10.L6_5) (s28 : CriticalFK.S10.L6_8) (s29 : CriticalFK.S10.P5_7_line) (s30 : CriticalFK.S10.P6_1)
    (s31 : CriticalFK.S10.U6_1a) (s32 : CriticalFK.S10.U6_1a_signs) (s33 : CriticalFK.S10.U6_1b) (s34 : CriticalFK.S10.U6_1c_disk)
    (s35 : CriticalFK.S10.U6_1c_removal) (s36 : CriticalFK.S10.U6_2a) (s37 : CriticalFK.S43.WholePlane) (s38 : CriticalFK.S43.WholePlaneMobius)
    (s39 : CriticalFK.S44.CritMap_exists) (s40 : CriticalFK.S44.CriticalReadout_measurable) (s41 : CriticalFK.S44.LabelInput_critical)
    (s42 : CriticalFK.S44.P5_3) (s43 : CriticalFK.S44.P5_3_mixed) (s44 : CriticalFK.S44.P5_7_line) (s45 : CriticalFK.S44.P5_7a)
    (s46 : CriticalFK.S44.Q13_chart) (s47 : CriticalFK.S44.Q13_dense) (s48 : CriticalFK.S44.Q13_fork) (s49 : CriticalFK.S44.Q13_fresh)
    (s50 : CriticalFK.S44.Q13_loops) (s51 : CriticalFK.S44.Q13_meet) (s52 : CriticalFK.S44.Q13_transport) (s53 : CriticalFK.S44.Q13_trunk)
    (s54 : CriticalFK.S44.Q16_curve) (s55 : CriticalFK.S44.Q17_clock) (s56 : CriticalFK.S44.Q17_law) (s57 : CriticalFK.S44.R_jumpNodes)
    (s58 : CriticalFK.S48.FanTheorem) (s59 : CriticalFK.S48.TreeExists) :
    CriticalFK.I01.U8_5_advance_actual := by
  have a1 : CriticalFK.P557.AlignedRings := CriticalFK.P1601.Gap3_of
  have a2 : CriticalFK.P1622.StandardBlocks := CriticalFK.P2175.StandardBlocks_of s59 s58 s26 s21
  have a3 : CriticalFK.P598.Gap1 := CriticalFK.P1546.Gap1_of s59 s58
  have a4 : CriticalFK.P1548.Gap3 := CriticalFK.P1548.Gap3_of s14 s59 s58 s26 s21 s22 s33 s30 s32 s23 s42 s24 s43 s47 s55 s15 s57
  have a5 : CriticalFK.K13.Gap6 := CriticalFK.P1551.Gap6_of s22 s21 s26 s30 s32 s59 s58
  have a6 : CriticalFK.K13.Gap7 := CriticalFK.P1552.Gap7_of s6 s23 s42 s24 s43 s47 s55 s59 s58 s21 s26 s30 s34 s35 s32 s31 s36 s27 s29 s25 s48 s39 s53 s50 s51 s40 s56 s52 s54 s28 s57 s22 s23 s32
  have a7 : CriticalFK.K13.Gap8 := CriticalFK.P1553.Gap8_closed s6 s21 s22 s23 s24 s25 s26 s27 s28 s29 s30 s31 s32 s34 s35 s36 s39 s40 s42 s43 s47 s48 s50 s51 s52 s53 s54 s55 s56 s57 s58 s59
  have a8 : CriticalFK.P1622.TwinEntries := CriticalFK.P1998.TwinEntries_of s59 s58 s22 s21 s26 s30 s32 s23 s42 s24 s43 s47 s55 s37 s38 s41 s56
  have a9 : CriticalFK.P1622.TwinKernels := CriticalFK.K20.TwinKernels_closed s59 s58 s8 s17 s16 s3 s9 s19 s1 s10 s4 s13 s5
  have a10 : CriticalFK.P701.MovingReadout := CriticalFK.P1856.MovingReadout_of s21 s22 s23 s24 s26 s42 s43 s47 s55 s58 s59
  have a11 : CriticalFK.K13.FairCoins := CriticalFK.P1809.FairCoins_of s21 s26 s30 s32 s50 s47 s46 s49 s52 s39 s53
  have a12 : CriticalFK.P1868.Gap2 := CriticalFK.P1894.Gap2_of s32 s21 s34 s35 s30 s46 s49 s52 s39 s53 s50 s47
  have a13 : CriticalFK.P1868.Gap3 := CriticalFK.P1895.Gap3_of s32 s21 s34 s35 s30 s46 s49 s52 s39 s53 s50 s47
  have a14 : CriticalFK.P1868.Gap4 := CriticalFK.P1896.Gap4_of s21 s30 s28 s6
  have a15 : CriticalFK.P1868.Gap5 := CriticalFK.P1897.Gap5_of s32 s21 s34 s35 s30 s28 s46 s49 s52 s39 s53 s50 s47
  have a16 : CriticalFK.P1868.Gap6 := CriticalFK.P1898.Gap6_of s21 s30 s28
  have a17 : CriticalFK.P1621.PairReaders := CriticalFK.P1621.PairReaders_of s59 s58 s22 s21 s26
  have a18 : CriticalFK.P2030.TiedFamily := CriticalFK.P2030.TiedFamily_of s6 s20 s59 s58 s22 s21 s26 s23 s23 s24 s25 s30 s32 s28 s29 s34 s35 s32 s42 s43 s47 s55 s39 s40 s44 s45 s46 s48 s49 s50 s51 s52 s53 s54 s56 s57
  have a19 : CriticalFK.P2030.TiedGap5 := CriticalFK.P2030.TiedGap5_of s6 s15 s14 s59 s58 s22 s21 s26 s23 s23 s24 s30 s32 s32 s42 s43 s47 s55
  have a20 : CriticalFK.P1899.Gap6 := CriticalFK.P2031.Gap6_of s22 s21 s26 s30 s32 s59 s58 s23 s42 s24 s43 s47 s55
  have a21 : CriticalFK.P1899.Gap7 := CriticalFK.P2032.Gap7_of s6 s59 s58 s22 s26
  have a22 : CriticalFK.P2067.ChartsNormal := CriticalFK.P2067.ChartsNormal_of s59 s58 s15 s14
  have a23 : CriticalFK.P1899.StandardSlices := CriticalFK.P2030.slices_from s6 a17 a18 a19 a20 a21 a22
  have a24 : CriticalFK.P1868.Gap8 := CriticalFK.P1815.Gap8_of s21 s30 s28
  have a25 : CriticalFK.P557.ShellCatalogue := CriticalFK.K20.P557Gap4_of a2 s6 s11 s16 s2 s1 s59 s58 s22 s31 s32 s21 s34 s35 s30 s26 s46 s49 s52 s39 s53 s50 s47 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a23 a24
  have a26 : CriticalFK.P557.ShellProducts := CriticalFK.P1603.Gap5_of s6 s3 s5 s12 s16 s7 s18
  have a27 : CriticalFK.P557.SurfaceLocalClass := CriticalFK.P1604.Gap6_of s21 s26 s30 s20
  have a28 : CriticalFK.P557.FrameKernels := CriticalFK.P1764.Gap7_of s59 s58
  exact CriticalFK.P557.advance_of_statements s6 s26 a1 a25 a26 a27 a28

#print axioms CriticalFK.P557.U8_5_advance_of
