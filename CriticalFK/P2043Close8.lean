import CriticalFK.I01StatementsActualFields
import CriticalFK.S07StatementsComplete
import CriticalFK.S44StatementsTexts
import CriticalFK.S07RepairP156
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S44StatementsField
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.S02StatementsFinal
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsEnergy
import CriticalFK.S08StatementsPalm
import CriticalFK.S10StatementsField
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S10StatementsReconstruction
import CriticalFK.P2040Final
import CriticalFK.P2041
import CriticalFK.S44StatementsNodes
import CriticalFK.P2008
import CriticalFK.P2043Plan

/-! P2043: closing of P1552.Gap8. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P2043.Gap8_closed
    (s1 : CriticalFK.I01.FieldInputMeasurable) (s2 : CriticalFK.S02.CLE4SphereLaw) (s3 : CriticalFK.S02.T1_1) (s4 : CriticalFK.S07.P5_3_complete)
    (s5 : CriticalFK.S07.P5_7_repaired) (s6 : CriticalFK.S07.P5_7a) (s7 : CriticalFK.S08.P5_9) (s8 : CriticalFK.S10.L6_8)
    (s9 : CriticalFK.S10.P5_7_line) (s10 : CriticalFK.S10.P6_1) (s11 : CriticalFK.S10.U6_1a_signs) (s12 : CriticalFK.S10.U6_1c_disk)
    (s13 : CriticalFK.S10.U6_1c_removal) (s14 : CriticalFK.S44.CriticalReadout_measurable) (s15 : CriticalFK.S44.P5_3)
    (s16 : CriticalFK.S44.P5_3_mixed) (s17 : CriticalFK.S44.Q13_dense) (s18 : CriticalFK.S44.Q13_fork) (s19 : CriticalFK.S44.Q16_curve)
    (s20 : CriticalFK.S44.Q17_clock) (s21 : CriticalFK.S44.Q17_law) (s22 : CriticalFK.S44.R_jumpNodes) (s23 : CriticalFK.S48.FanTheorem)
    (s24 : CriticalFK.S48.TreeExists) :
    CriticalFK.P1552.Gap8 := by
  have a1 : CriticalFK.P1552.Gap5 := CriticalFK.P2040.Gap5_of s1 s4 s15 s5 s16 s17 s20 s18 s9 s6 s14 s21 s2 s10 s8 s19 s7 s11 s24 s23 s12 s13
  have a2 : CriticalFK.P1552.Gap6 := CriticalFK.P2041.Gap6_of s1 s2 s7 s10 s11 s9 s6 s15 s16 s17 s20 s18 s14 s21 s8 s4 s5
  have a3 : CriticalFK.P1553.Gap3 := CriticalFK.P2008.Gap3_of s3 s2 s7 s10 s8 s9 s11 s24 s23 s4 s6 s5 s15 s16 s17 s20 s18 s21 s22
  exact CriticalFK.P2043.Gap8_plan a1 a2 a3 s3 s2 s7 s10 s8 s9 s11 s24 s23 s4 s6 s5 s15 s16 s17 s20 s18 s21 s22

#print axioms CriticalFK.P2043.Gap8_closed
