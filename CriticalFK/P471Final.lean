import CriticalFK.P471Approach
import CriticalFK.P471Plan
import CriticalFK.P471Return
import CriticalFK.P750Final
import CriticalFK.P751Main
import CriticalFK.P752
import CriticalFK.P753Main
import CriticalFK.P754Gap5
import CriticalFK.P755
import CriticalFK.P756
import CriticalFK.P757Main

/-! The plan P471 with all its pieces put in. -/

theorem CriticalFK.P471.Q17_clock_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.CriticalReadout_measurable)
    (h3 : CriticalFK.S44.Q13_transport)
    (h4 : CriticalFK.S44.Q13_dense)
    (h5 : CriticalFK.S44.Q13_fork)
    (h6 : CriticalFK.S44.Q15_path)
    (h7 : CriticalFK.S44.Q14_times)
    (h8 : CriticalFK.S44.Q17_approach) :
    CriticalFK.S44.Q17_clock :=
  (@CriticalFK.P471.Q17_clock_plan CriticalFK.P750.Gap1_of CriticalFK.P751.Gap2_of CriticalFK.P752.Gap3_of CriticalFK.P753.Gap4_of CriticalFK.P754.Gap5_of h1 h2 h3 h4 h5 h6 h7 h8)

theorem CriticalFK.P471.Q17_law_of
    (h1 : CriticalFK.S44.CritMap_exists)
    (h2 : CriticalFK.S44.CriticalReadout_measurable)
    (h3 : CriticalFK.S44.Q13_transport)
    (h4 : CriticalFK.S44.Q13_dense)
    (h5 : CriticalFK.S44.Q15_path)
    (h6 : CriticalFK.S44.Q15_marked)
    (h7 : CriticalFK.S44.Q14_times)
    (h8 : CriticalFK.S44.Q17_approach)
    (h9 : CriticalFK.S44.Q17_clock) :
    CriticalFK.S44.Q17_law :=
  (@CriticalFK.P471.Q17_law_plan CriticalFK.P751.Gap2_of CriticalFK.P755.Gap6_of CriticalFK.P756.Gap7_of CriticalFK.P757.Gap8_of h1 h2 h3 h4 h5 h6 h7 h8 h9)
