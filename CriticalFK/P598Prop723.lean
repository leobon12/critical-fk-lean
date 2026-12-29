import CriticalFK.I01StatementsActualFields
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.P1546
import CriticalFK.I01StatementsCoupling
import CriticalFK.S08StatementsPalm
import CriticalFK.S02StatementsFinal
import CriticalFK.S10StatementsReconstruction
import CriticalFK.P2145
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsField
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.P2146
import CriticalFK.P2147
import CriticalFK.P2148
import CriticalFK.P2149
import CriticalFK.P2150
import CriticalFK.P2151Final
import CriticalFK.P2152
import CriticalFK.S44StatementsNodes
import CriticalFK.P2153Final
import CriticalFK.P1548Plan
import CriticalFK.S10StatementsEnergy
import CriticalFK.S44StatementsField
import CriticalFK.P1550Final
import CriticalFK.P1551
import CriticalFK.S10StatementsFans
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.P1552Final
import CriticalFK.P1553Close
import CriticalFK.K20Base

/-! P598: closing of I01.P7_23_actual. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P598.P7_23_proved
    (s1 : CriticalFK.I01.FieldInputMeasurable) (s2 : CriticalFK.I01.MosaicLimitsExist) (s3 : CriticalFK.I01.PrimaryExtractionExists)
    (s4 : CriticalFK.S02.CLE4SphereLaw) (s5 : CriticalFK.S02.T1_1) (s6 : CriticalFK.S07.P5_3_complete) (s7 : CriticalFK.S07.P5_7_repaired)
    (s8 : CriticalFK.S07.P5_7a) (s9 : CriticalFK.S08.P5_9) (s10 : CriticalFK.S10.L6_5) (s11 : CriticalFK.S10.L6_8) (s12 : CriticalFK.S10.P5_7_line)
    (s13 : CriticalFK.S10.P6_1) (s14 : CriticalFK.S10.U6_1a) (s15 : CriticalFK.S10.U6_1a_signs) (s16 : CriticalFK.S10.U6_1b)
    (s17 : CriticalFK.S10.U6_1c_disk) (s18 : CriticalFK.S10.U6_1c_removal) (s19 : CriticalFK.S10.U6_2a) (s20 : CriticalFK.S44.CritMap_exists)
    (s21 : CriticalFK.S44.CriticalReadout_measurable) (s22 : CriticalFK.S44.P5_3) (s23 : CriticalFK.S44.P5_3_mixed) (s24 : CriticalFK.S44.Q13_chart)
    (s25 : CriticalFK.S44.Q13_dense) (s26 : CriticalFK.S44.Q13_fork) (s27 : CriticalFK.S44.Q13_fresh) (s28 : CriticalFK.S44.Q13_loops)
    (s29 : CriticalFK.S44.Q13_meet) (s30 : CriticalFK.S44.Q13_transport) (s31 : CriticalFK.S44.Q13_trunk) (s32 : CriticalFK.S44.Q16_curve)
    (s33 : CriticalFK.S44.Q17_clock) (s34 : CriticalFK.S44.Q17_law) (s35 : CriticalFK.S44.R_jumpNodes) (s36 : CriticalFK.S48.FanTheorem)
    (s37 : CriticalFK.S48.TreeExists) :
    CriticalFK.I01.P7_23_actual := by
  have a1 : CriticalFK.P598.Gap1 := CriticalFK.P1546.Gap1_of s37 s36
  have a2 : CriticalFK.P1548.Gap11 := CriticalFK.P2145.Gap11_of s37 s36 s5 s4 s9
  have a3 : CriticalFK.P1548.Gap12 := CriticalFK.P2146.Gap12_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33 s3 s2
  have a4 : CriticalFK.P1548.Gap13 := CriticalFK.P2147.Gap13_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33
  have a5 : CriticalFK.P1548.Gap14 := CriticalFK.P2148.Gap14_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33
  have a6 : CriticalFK.P1548.Gap15 := CriticalFK.P2149.Gap15_of s37 s36 s4 s16
  have a7 : CriticalFK.P1548.Gap16 := CriticalFK.P2150.Gap16_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33
  have a8 : CriticalFK.P1548.Gap17 := CriticalFK.P2151.Gap17_of s37 s36 s3 s2 s5 s4 s9 s13 s15 s6 s22 s7 s23 s25 s33 s16
  have a9 : CriticalFK.P1548.Gap18 := CriticalFK.P2152.Gap18_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33
  have a10 : CriticalFK.P1548.Gap19 := CriticalFK.P2153.Gap19_of s5 s4 s9 s13 s15 s37 s36 s6 s22 s7 s23 s25 s33 s35
  have a11 : CriticalFK.P1548.Gap3 := CriticalFK.P1548.Gap3_plan s2 s37 s36 s9 s4 s5 s16 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have a12 : CriticalFK.P1550.PatchPools := CriticalFK.P1550.PatchPools_of s1 s15 s4 s17 s18 s13 s11 s9 s24 s27 s30 s20 s31 s28 s25
  have a13 : CriticalFK.K13.Gap6 := CriticalFK.P1551.Gap6_of s5 s4 s9 s13 s15 s37 s36
  have a14 : CriticalFK.K13.Gap7 := CriticalFK.P1552.Gap7_of s1 s6 s22 s7 s23 s25 s33 s37 s36 s4 s9 s13 s17 s18 s15 s14 s19 s10 s12 s8 s26 s20 s31 s28 s29 s21 s34 s30 s32 s11 s35 s5 s6 s15
  have a15 : CriticalFK.K13.Gap8 := CriticalFK.P1553.Gap8_closed s1 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 s15 s17 s18 s19 s20 s21 s22 s23 s25 s26 s28 s29 s30 s31 s32 s33 s34 s35 s36 s37
  exact CriticalFK.K20.P7_23_of s1 a1 a11 a12 a13 a14 a15

#print axioms CriticalFK.P598.P7_23_proved
