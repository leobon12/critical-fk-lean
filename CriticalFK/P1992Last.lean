import CriticalFK.S02StatementsFinal
import CriticalFK.S08StatementsPalm
import CriticalFK.S10StatementsWalls
import CriticalFK.S10StatementsField
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsFan
import CriticalFK.S44StatementsTexts
import CriticalFK.S44StatementsMap
import CriticalFK.S44StatementsContacts
import CriticalFK.S44StatementsField
import CriticalFK.S44StatementsLine
import CriticalFK.S07StatementsComplete
import CriticalFK.S07RepairP156
import CriticalFK.P2054
import CriticalFK.S10StatementsCapture
import CriticalFK.S44StatementsNodes
import CriticalFK.P2055
import CriticalFK.S10StatementsEnergy
import CriticalFK.P2056
import CriticalFK.P2057Close
import CriticalFK.S07StatementsContinuations
import CriticalFK.S10StatementsReconstruction
import CriticalFK.P2058Final
import CriticalFK.P2042
import CriticalFK.P2043Last
import CriticalFK.P2008Last
import CriticalFK.P1992

/-! P1992: closing of P1998.Gap6. Open pieces left: . -/
open CriticalFK in
theorem CriticalFK.P1992.Gap6_last
    (s1 : CriticalFK.S02.CLE4SphereLaw) (s2 : CriticalFK.S02.T1_1) (s3 : CriticalFK.S07.P5_3_complete) (s4 : CriticalFK.S07.P5_7_repaired)
    (s5 : CriticalFK.S07.P5_7a) (s6 : CriticalFK.S08.P5_9) (s7 : CriticalFK.S10.L6_8) (s8 : CriticalFK.S10.P5_7_line) (s9 : CriticalFK.S10.P6_1)
    (s10 : CriticalFK.S10.U6_1a_signs) (s11 : CriticalFK.S10.U6_1c_disk) (s12 : CriticalFK.S10.U6_1c_removal) (s13 : CriticalFK.S44.CritMap_exists)
    (s14 : CriticalFK.S44.CriticalReadout_measurable) (s15 : CriticalFK.S44.P5_3) (s16 : CriticalFK.S44.P5_3_mixed) (s17 : CriticalFK.S44.P5_7_line)
    (s18 : CriticalFK.S44.P5_7a) (s19 : CriticalFK.S44.Q13_chart) (s20 : CriticalFK.S44.Q13_dense) (s21 : CriticalFK.S44.Q13_fork)
    (s22 : CriticalFK.S44.Q13_fresh) (s23 : CriticalFK.S44.Q13_loops) (s24 : CriticalFK.S44.Q13_meet) (s25 : CriticalFK.S44.Q13_transport)
    (s26 : CriticalFK.S44.Q13_trunk) (s27 : CriticalFK.S44.Q16_curve) (s28 : CriticalFK.S44.Q17_clock) (s29 : CriticalFK.S44.Q17_law)
    (s30 : CriticalFK.S44.R_jumpNodes) (s31 : CriticalFK.S48.FanTheorem) (s32 : CriticalFK.S48.TreeExists) :
    CriticalFK.P1998.Gap6 := by
  have a1 : CriticalFK.P1993.Gap1 := CriticalFK.P2054.Gap1_of s32 s31 s1 s6 s9 s10 s17 s18 s3 s15 s4 s16 s20 s28 s21 s27 s29
  have a2 : CriticalFK.P1993.Gap2 := CriticalFK.P2055.Gap2_of s1 s9 s10 s8 s3 s4 s15 s16 s20 s28 s29 s14 s30 s22
  have a3 : CriticalFK.P1993.Gap3 := CriticalFK.P2056.Gap3_of s1 s9 s7 s10 s32 s31 s15 s20 s22
  have a4 : CriticalFK.P1993.Gap4 := CriticalFK.P2057.Gap4_of s30 s1 s9 s3 s15 s4 s16 s20 s28
  have a5 : CriticalFK.P1993.Gap5 := CriticalFK.P2058.Gap5_of s1 s9 s8 s5 s15 s16 s20 s28 s21 s14 s29 s6 s11 s12 s10 s3 s4 s32 s31 s27
  have a6 : CriticalFK.P1993.Gap6 := CriticalFK.P2042.Gap6_of s30 s1 s9 s3 s15 s4 s16 s20 s28 s14 s29 s10 s22
  have a7 : CriticalFK.P1993.Gap7 := CriticalFK.P2043.Gap7_of s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 s12 s14 s15 s16 s17 s18 s20 s21 s22 s27 s28 s29 s30 s31 s32
  have a8 : CriticalFK.P1993.Gap8 := CriticalFK.P2008.Gap8_of s1 s2 s3 s4 s5 s6 s8 s9 s10 s11 s12 s14 s15 s16 s20 s21 s22 s27 s28 s29 s30 s31 s32
  exact CriticalFK.P1992.Gap6_of s2 s1 s6 s9 s10 s32 s31 s15 s23 s24 s20 s28 s19 s22 s25 s13 s26 a1 a2 a3 a4 a5 a6 a7 a8

#print axioms CriticalFK.P1992.Gap6_last
