import CriticalFK.P620Plan
import CriticalFK.P772
import CriticalFK.P773
import CriticalFK.P774Green
import CriticalFK.P775
import CriticalFK.P776
import CriticalFK.P777
import CriticalFK.P778Gap7
import CriticalFK.P779

/-! The plan P620 with all its pieces put in. -/

theorem CriticalFK.P620.E4_limit_of
    (h1 : CriticalFK.S49.E4_length)
    (h2 : CriticalFK.S49.E4_chain) :
    CriticalFK.S49.E4_limit :=
  (@CriticalFK.P620.E4_limit_plan CriticalFK.P772.Gap1_of CriticalFK.P773.Gap2_of CriticalFK.P774.Gap3_of h1 h2)

theorem CriticalFK.P620.E4_count_of
    (h1 : CriticalFK.S49.E3_transfer)
    (h2 : CriticalFK.S49.E4_chain)
    (h3 : CriticalFK.S49.E1_twoEnded)
    (h4 : CriticalFK.S49.LoopNames) :
    CriticalFK.S49.E4_count :=
  (@CriticalFK.P620.E4_count_plan (@CriticalFK.P775.Gap4_of h1 h2) CriticalFK.P776.Gap5_of h2 h3 h4)

theorem CriticalFK.P620.E4_constant_of
    (h1 : CriticalFK.S49.E3_area)
    (h2 : CriticalFK.S49.E1_marks)
    (h3 : CriticalFK.S49.E4_count)
    (h4 : CriticalFK.S49.E4_bound)
    (h5 : CriticalFK.S49.E4_limit) :
    CriticalFK.S49.E4_constant :=
  (@CriticalFK.P620.E4_constant_plan CriticalFK.P777.Gap6_of CriticalFK.P778.Gap7_of CriticalFK.P779.Gap8_of h1 h2 h3 h4 h5)
