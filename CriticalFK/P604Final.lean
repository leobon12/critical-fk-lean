import CriticalFK.P604Plan
import CriticalFK.P844Gap1
import CriticalFK.P845
import CriticalFK.P846
import CriticalFK.P847Gap4
import CriticalFK.P848
import CriticalFK.P849
import CriticalFK.P850
import CriticalFK.P851

/-! The plan P604 with all its pieces put in. -/

theorem CriticalFK.P604.E1_polar_of
    (h1 : CriticalFK.S49.E1_below)
    (h2 : CriticalFK.S49.E1_chart)
    (h3 : CriticalFK.S49.E1_marks)
    (h4 : CriticalFK.S01.U2_2_Coupling)
    (h5 : CriticalFK.S01.L2_4)
    (h6 : CriticalFK.S01.E2_4)
    (h7 : CriticalFK.S04.U4_2_local_chaos)
    (h8 : CriticalFK.S04.U4_2_unit_limit)
    (h9 : CriticalFK.S04.U4_2_untilted_limit)
    (h10 : CriticalFK.S04.U4_2_vanishing_tilt) :
    CriticalFK.S49.E1_polar :=
  (@CriticalFK.P604.E1_polar_plan CriticalFK.P844.Gap1_of CriticalFK.P845.Gap2_of CriticalFK.P846.Gap3_of CriticalFK.P847.Gap4_of CriticalFK.P848.Gap5_of CriticalFK.P849.Gap6_of CriticalFK.P850.Gap7_of CriticalFK.P851.Gap8_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
