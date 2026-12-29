import CriticalFK.P1450
import CriticalFK.P1451
import CriticalFK.P1452
import CriticalFK.P1453Local
import CriticalFK.P1454Grid
import CriticalFK.P1455
import CriticalFK.P568Plan

/-! The plan P568 with all its pieces put in. -/

theorem CriticalFK.P568.P8_1_ordinary_actual_of
    (h1 : CriticalFK.S02.CLE4SphereLaw)
    (h2 : CriticalFK.S08.P5_9)
    (h3 : CriticalFK.S10.P6_1)
    (h4 : CriticalFK.I01.WholeWallExhaustion)
    (h5 : CriticalFK.I01.OrdinaryGivenFields)
    (h6 : CriticalFK.I01.OrdinaryProposalRealization_repaired)
    (h7 : CriticalFK.S15.U8_2_localclass) :
    CriticalFK.I01.P8_1_ordinary_actual :=
  (@CriticalFK.P568.P8_1_ordinary_actual_plan CriticalFK.P1450.Gap1_of (@CriticalFK.P1451.Gap2_of h1 h2 h3 h4) CriticalFK.P1452.Gap3_of CriticalFK.P1453.Gap4_of CriticalFK.P1454.Gap5_of CriticalFK.P1455.Gap6_of h5 h6 h7)
