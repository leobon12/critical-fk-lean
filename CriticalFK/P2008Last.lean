import CriticalFK.S02StatementsFinal
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsCapture
import CriticalFK.S07StatementsContinuations
import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S44StatementsField
import CriticalFK.S08StatementsPalm
import CriticalFK.S10StatementsReconstruction
import CriticalFK.S10StatementsField
import CriticalFK.S07StatementsComplete
import CriticalFK.S07RepairP156
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.P2058Final
import CriticalFK.S44StatementsNodes
import CriticalFK.P2008

/-! P2008: closing of P1993.Gap8. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P2008.Gap8_of
    (s1 : CriticalFK.S02.CLE4SphereLaw) (s2 : CriticalFK.S02.T1_1) (s3 : CriticalFK.S07.P5_3_complete) (s4 : CriticalFK.S07.P5_7_repaired)
    (s5 : CriticalFK.S07.P5_7a) (s6 : CriticalFK.S08.P5_9) (s7 : CriticalFK.S10.P5_7_line) (s8 : CriticalFK.S10.P6_1) (s9 : CriticalFK.S10.U6_1a_signs)
    (s10 : CriticalFK.S10.U6_1c_disk) (s11 : CriticalFK.S10.U6_1c_removal) (s12 : CriticalFK.S44.CriticalReadout_measurable)
    (s13 : CriticalFK.S44.P5_3) (s14 : CriticalFK.S44.P5_3_mixed) (s15 : CriticalFK.S44.Q13_dense) (s16 : CriticalFK.S44.Q13_fork)
    (s17 : CriticalFK.S44.Q13_fresh) (s18 : CriticalFK.S44.Q16_curve) (s19 : CriticalFK.S44.Q17_clock) (s20 : CriticalFK.S44.Q17_law)
    (s21 : CriticalFK.S44.R_jumpNodes) (s22 : CriticalFK.S48.FanTheorem) (s23 : CriticalFK.S48.TreeExists) :
    CriticalFK.P1993.Gap8 := by
  have a1 : CriticalFK.P1993.Gap5 := CriticalFK.P2058.Gap5_of s1 s8 s7 s5 s13 s14 s15 s19 s16 s12 s20 s6 s10 s11 s9 s3 s4 s23 s22 s18
  exact CriticalFK.P2008.Gap8_plan a1 s2 s1 s6 s8 s7 s9 s23 s22 s3 s5 s4 s13 s14 s15 s19 s16 s20 s21 s17

#print axioms CriticalFK.P2008.Gap8_of
