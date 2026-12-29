import CriticalFK.P1940
import CriticalFK.P1944Plan
import CriticalFK.P1974
import CriticalFK.P1975
import CriticalFK.P1976Main
import CriticalFK.P1977
import CriticalFK.P1978Main

/-! The plan P1944 with all its pieces put in. -/

theorem CriticalFK.P1944.Gap5_of
    (h1 : CriticalFK.S44.P5_3)
    (h2 : CriticalFK.S44.TourUnique)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock)
    (h6 : CriticalFK.S02.CLE4SphereLaw)
    (h7 : CriticalFK.S10.P6_1)
    (h8 : CriticalFK.S44.CritMap_exists)
    (h9 : CriticalFK.S44.Q13_dense)
    (h10 : CriticalFK.S44.R_coupling)
    (h11 : CriticalFK.S44.R_marked)
    (h12 : CriticalFK.S44.P5_3_mixed)
    (h13 : CriticalFK.S44.Q13_grid)
    (h14 : CriticalFK.S09.LabelInput_critical)
    (h15 : CriticalFK.S44.Q16_source)
    (h16 : CriticalFK.S44.R_jumpNodes)
    (h17 : CriticalFK.S44.Q13_fork)
    (h18 : CriticalFK.S44.R_lists)
    (h19 : CriticalFK.S44.Q13_target)
    (h20 : CriticalFK.S10.P5_7_line)
    (h21 : CriticalFK.S07.P5_7a) :
    CriticalFK.P1854.Gap5 :=
  (@CriticalFK.P1944.callers_plan (@CriticalFK.P1940.Gap1_of h1 h2 h3 h4 h5) h6 h7 CriticalFK.P1974.Gap1_of (@CriticalFK.P1975.Gap2_of h1 h2 h3 h4 h5 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19) (@CriticalFK.P1976.Gap3_of h20 h21 h1 h3 h4 h13) (@CriticalFK.P1977.Gap4_of h1 h3 h4 h5) CriticalFK.P1978.Gap5_of)
