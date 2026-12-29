import CriticalFK.I01StatementsActualFields
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.P2036
import CriticalFK.S02StatementsFinal
import CriticalFK.S08StatementsPalm
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsReconstruction
import CriticalFK.S10StatementsField
import CriticalFK.S10StatementsFans
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.S44StatementsField
import CriticalFK.P2037
import CriticalFK.P2038
import CriticalFK.S10StatementsEnergy
import CriticalFK.P2006Final
import CriticalFK.P2040Final
import CriticalFK.P2041
import CriticalFK.S44StatementsNodes
import CriticalFK.P2042
import CriticalFK.P2043Close8
import CriticalFK.P2005
import CriticalFK.P2008
import CriticalFK.P1553Plan

/-! P1553: closing of K13.Gap8. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P1553.Gap8_closed
    (s1 : CriticalFK.I01.FieldInputMeasurable) (s2 : CriticalFK.S02.CLE4SphereLaw) (s3 : CriticalFK.S02.T1_1) (s4 : CriticalFK.S07.P5_3_complete)
    (s5 : CriticalFK.S07.P5_7_repaired) (s6 : CriticalFK.S07.P5_7a) (s7 : CriticalFK.S08.P5_9) (s8 : CriticalFK.S10.L6_5) (s9 : CriticalFK.S10.L6_8)
    (s10 : CriticalFK.S10.P5_7_line) (s11 : CriticalFK.S10.P6_1) (s12 : CriticalFK.S10.U6_1a) (s13 : CriticalFK.S10.U6_1a_signs)
    (s14 : CriticalFK.S10.U6_1c_disk) (s15 : CriticalFK.S10.U6_1c_removal) (s16 : CriticalFK.S10.U6_2a) (s17 : CriticalFK.S44.CritMap_exists)
    (s18 : CriticalFK.S44.CriticalReadout_measurable) (s19 : CriticalFK.S44.P5_3) (s20 : CriticalFK.S44.P5_3_mixed) (s21 : CriticalFK.S44.Q13_dense)
    (s22 : CriticalFK.S44.Q13_fork) (s23 : CriticalFK.S44.Q13_loops) (s24 : CriticalFK.S44.Q13_meet) (s25 : CriticalFK.S44.Q13_transport)
    (s26 : CriticalFK.S44.Q13_trunk) (s27 : CriticalFK.S44.Q16_curve) (s28 : CriticalFK.S44.Q17_clock) (s29 : CriticalFK.S44.Q17_law)
    (s30 : CriticalFK.S44.R_jumpNodes) (s31 : CriticalFK.S48.FanTheorem) (s32 : CriticalFK.S48.TreeExists) :
    CriticalFK.K13.Gap8 := by
  have a1 : CriticalFK.P1552.Gap1 := CriticalFK.P2036.Gap1_of s1 s4 s19 s5 s20 s21 s28 s32 s31
  have a2 : CriticalFK.P1552.Gap2 := CriticalFK.P2037.Gap2_of s1 s2 s7 s11 s14 s15 s13 s12 s16 s8 s10 s6 s19 s20 s21 s28 s22 s17 s26 s23 s24 s18 s29
  have a3 : CriticalFK.P1552.Gap3 := CriticalFK.P2038.Gap3_of s2 s11 s10 s25 s27 s28
  have a4 : CriticalFK.P1552.Gap4 := CriticalFK.P2006.Gap4_of s1 s2 s7 s11 s13 s10 s6 s19 s20 s21 s28 s22 s18 s29 s9
  have a5 : CriticalFK.P1552.Gap5 := CriticalFK.P2040.Gap5_of s1 s4 s19 s5 s20 s21 s28 s22 s10 s6 s18 s29 s2 s11 s9 s27 s7 s13 s32 s31 s14 s15
  have a6 : CriticalFK.P1552.Gap6 := CriticalFK.P2041.Gap6_of s1 s2 s7 s11 s13 s10 s6 s19 s20 s21 s28 s22 s18 s29 s9 s4 s5
  have a7 : CriticalFK.P1552.Gap7 := CriticalFK.P2042.Gap7_of s30 s2 s11 s4 s19 s5 s20 s21 s28 s18 s29
  have a8 : CriticalFK.P1552.Gap8 := CriticalFK.P2043.Gap8_closed s1 s2 s3 s4 s5 s6 s7 s9 s10 s11 s13 s14 s15 s18 s19 s20 s21 s22 s27 s28 s29 s30 s31 s32
  have a9 : CriticalFK.P1553.Gap1 := CriticalFK.P2005.Gap1_of s1 s4 s19 s5 s20 s21 s28 s22 s10 s6 s18 s29 s2 s11
  have a10 : CriticalFK.P1553.Gap2 := CriticalFK.P2006.Gap2_of s1 s2 s7 s11 s13 s10 s6 s19 s20 s21 s28 s22 s18 s29 s9
  have a11 : CriticalFK.P1553.Gap3 := CriticalFK.P2008.Gap3_of s3 s2 s7 s11 s9 s10 s13 s32 s31 s4 s6 s5 s19 s20 s21 s28 s22 s29 s30
  have a12 : CriticalFK.P1553.Gap4 := CriticalFK.P2008.Gap4_of s3 s2 s7 s11 s10 s13 s32 s31 s4 s6 s5 s19 s20 s21 s28 s22 s29 s30
  exact CriticalFK.P1553.Gap8_plan s1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12

#print axioms CriticalFK.P1553.Gap8_closed
