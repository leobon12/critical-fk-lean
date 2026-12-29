import CriticalFK.P1051
import CriticalFK.P1052
import CriticalFK.P1053Last
import CriticalFK.P1054
import CriticalFK.P1055
import CriticalFK.P1056Final
import CriticalFK.P1057
import CriticalFK.P1058
import CriticalFK.P615Plan

/-! The plan P615 with all its pieces put in. -/

theorem CriticalFK.P615.E2_first_of
    (h1 : CriticalFK.S41.C1)
    (h2 : CriticalFK.S41.C2)
    (h3 : CriticalFK.S49.E1_polar)
    (h4 : CriticalFK.S49.E2_loops)
    (h5 : CriticalFK.S49.E2_reach)
    (h6 : CriticalFK.S49.E2_success)
    (h7 : CriticalFK.S49.E1_marks)
    (h8 : CriticalFK.S49.E1_loops)
    (h9 : CriticalFK.S43.WholePlane)
    (h10 : CriticalFK.S43.WholePlaneMobius)
    (h11 : CriticalFK.S41.LinesRemovable)
    (h12 : CriticalFK.S49.E2_marks)
    (h13 : CriticalFK.S49.E2_tree)
    (h14 : CriticalFK.S49.E2_ring)
    (h15 : CriticalFK.S49.E1_charted)
    (h16 : CriticalFK.S01.L2_5)
    (h17 : CriticalFK.S01.U2_5_NullSets)
    (h18 : CriticalFK.S49.E2_count)
    (h19 : CriticalFK.S43.NestedDisk)
    (h20 : CriticalFK.S49.LoopNames) :
    CriticalFK.S49.E2_first :=
  (@CriticalFK.P615.E2_first_plan CriticalFK.P1051.Gap1_of CriticalFK.P1052.Gap2_of (@CriticalFK.P1054.Gap4_of h1 h2) CriticalFK.P1055.Gap5_of CriticalFK.P1056.Gap6_of (@CriticalFK.P1057.Gap7_of h3) (@CriticalFK.P1053.Gap3_of h1 h2 h4 h5 h6 h7 h8 h3 h9 h10) h1 h2 h11 h12 h5 h6 h4 h13 h14 h15 h16 h17 h18 h19 h20 h7)

theorem CriticalFK.P615.E2_deep_of
    (h1 : CriticalFK.S41.C1)
    (h2 : CriticalFK.S41.C2)
    (h3 : CriticalFK.S49.E1_polar)
    (h4 : CriticalFK.S43.NestedDisk)
    (h5 : CriticalFK.S49.E2_loops)
    (h6 : CriticalFK.S49.E2_reach)
    (h7 : CriticalFK.S49.E2_success)
    (h8 : CriticalFK.S49.E1_marks)
    (h9 : CriticalFK.S49.E1_loops)
    (h10 : CriticalFK.S43.WholePlane)
    (h11 : CriticalFK.S43.WholePlaneMobius)
    (h12 : CriticalFK.S41.LinesRemovable)
    (h13 : CriticalFK.S49.E2_marks)
    (h14 : CriticalFK.S49.E2_tree)
    (h15 : CriticalFK.S49.E2_ring)
    (h16 : CriticalFK.S49.E1_charted)
    (h17 : CriticalFK.S01.L2_5)
    (h18 : CriticalFK.S01.U2_5_NullSets)
    (h19 : CriticalFK.S49.E2_count)
    (h20 : CriticalFK.S49.LoopNames)
    (h21 : CriticalFK.S49.E2_next)
    (h22 : CriticalFK.S49.LoopsRemovable) :
    CriticalFK.S49.E2_deep :=
  (@CriticalFK.P615.E2_deep_plan CriticalFK.P1051.Gap1_of CriticalFK.P1052.Gap2_of (@CriticalFK.P1054.Gap4_of h1 h2) CriticalFK.P1055.Gap5_of CriticalFK.P1056.Gap6_of (@CriticalFK.P1057.Gap7_of h3) (@CriticalFK.P1058.Gap8_of h4) (@CriticalFK.P1053.Gap3_of h1 h2 h5 h6 h7 h8 h9 h3 h10 h11) h1 h2 h12 h13 h6 h7 h5 h14 h15 h16 h17 h18 h19 h4 h20 h8 h21 h22)
