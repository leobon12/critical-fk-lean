import CriticalFK.P1854Plan
import CriticalFK.P1940
import CriticalFK.P1941
import CriticalFK.P1942Final
import CriticalFK.P1943
import CriticalFK.P1944Final
import CriticalFK.P1945
import CriticalFK.P1946Final
import CriticalFK.P1947

/-! The plan P1854 with all its pieces put in. -/

theorem CriticalFK.P1854.RealizedExists_of
    (h1 : CriticalFK.S44.P5_3)
    (h2 : CriticalFK.S44.TourUnique)
    (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock)
    (h6 : CriticalFK.S44.Q13_dense)
    (h7 : CriticalFK.S44.R_coupling)
    (h8 : CriticalFK.S44.R_marked)
    (h9 : CriticalFK.S44.P5_3_mixed)
    (h10 : CriticalFK.S44.Q13_grid)
    (h11 : CriticalFK.S09.LabelInput_critical)
    (h12 : CriticalFK.S44.Q16_source)
    (h13 : CriticalFK.S08.P5_9)
    (h14 : CriticalFK.S02.CLE4SphereLaw)
    (h15 : CriticalFK.S43.U6_1a_signs)
    (h16 : CriticalFK.S10.P6_1)
    (h17 : CriticalFK.S48.LengthAgreement)
    (h18 : CriticalFK.S10.U6_1h)
    (h19 : CriticalFK.S44.CritMap_exists)
    (h20 : CriticalFK.S44.R_jumpNodes)
    (h21 : CriticalFK.S44.Q13_fork)
    (h22 : CriticalFK.S44.R_lists)
    (h23 : CriticalFK.S44.Q13_target)
    (h24 : CriticalFK.S10.P5_7_line)
    (h25 : CriticalFK.S07.P5_7a) :
    CriticalFK.H18.RealizedExists :=
  (@CriticalFK.P1854.exists_plan (@CriticalFK.P1940.Gap1_of h1 h2 h3 h4 h5) (@CriticalFK.P1941.Gap2_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) (@CriticalFK.P1942.Gap3_of h13 h14 h15 h16 h17 h18) (@CriticalFK.P1943.Gap4_of h1 h2 h3 h4 h5 h19 h6 h7 h8 h9 h10 h11 h12 h20 h21 h22) (@CriticalFK.P1944.Gap5_of h1 h2 h3 h4 h5 h14 h16 h19 h6 h7 h8 h9 h10 h11 h12 h20 h21 h22 h23 h24 h25) (@CriticalFK.P1945.Gap6_of h1 h3 h4 h5 h20 h14 h16) CriticalFK.P1946.Gap7_of CriticalFK.P1947.Gap8_of)
