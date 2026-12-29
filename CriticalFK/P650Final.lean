import CriticalFK.P1717
import CriticalFK.P1718Main
import CriticalFK.P1719Main
import CriticalFK.P1720Main
import CriticalFK.P1721Main
import CriticalFK.P1722
import CriticalFK.P1723
import CriticalFK.P1724
import CriticalFK.P650Plan

/-! The plan P650 with all its pieces put in. -/

theorem CriticalFK.P650.StepExists_of
    (h1 : CriticalFK.S44.P5_3)
    (h2 : CriticalFK.S44.TourUnique)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock)
    (h6 : CriticalFK.S44.CritMap_exists)
    (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S44.R_coupling)
    (h9 : CriticalFK.S44.R_marked)
    (h10 : CriticalFK.S44.P5_3_mixed)
    (h11 : CriticalFK.S44.Q13_grid)
    (h12 : CriticalFK.S09.LabelInput_critical)
    (h13 : CriticalFK.S44.Q16_source) :
    CriticalFK.S48.StepExists :=
  (@CriticalFK.P650.StepExists_plan (@CriticalFK.P1717.Gap1_of h1 h2 h3 h4 h5) (@CriticalFK.P1718.Gap2_of h6 h2 h1 h4) CriticalFK.P1719.Gap3_of (@CriticalFK.P1720.Gap4_of h3 h6) CriticalFK.P1721.Gap5_of (@CriticalFK.P1722.Gap6_of h6 h7 h5 h8 h9) CriticalFK.P1723.Gap7_of (@CriticalFK.P1724.Gap8_of h1 h10 h2 h3 h4 h11) h1 h10 h12 h13)
