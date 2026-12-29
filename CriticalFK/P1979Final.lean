import CriticalFK.P1979
import CriticalFK.P1963

/-! P1979: one sphere of area one with its exploration, from named steps only (`P1942.Gap1` is proved by P1963). -/

namespace CriticalFK.P1979

theorem UnitRealizedSome_final (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return) (h5 : CriticalFK.S44.Q17_clock) (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_dense) (h8 : CriticalFK.S44.R_coupling) (h9 : CriticalFK.S44.R_marked) (h10 : CriticalFK.S44.P5_3_mixed) (h11 : CriticalFK.S44.Q13_grid) (h12 : CriticalFK.S09.LabelInput_critical) (h13 : CriticalFK.S44.Q16_source) (h14 : CriticalFK.S44.R_jumpNodes) (h15 : CriticalFK.S44.Q13_fork) (h16 : CriticalFK.S44.R_lists) (h17 : CriticalFK.S44.Q13_target) (h18 : CriticalFK.S10.P5_7_line) (h19 : CriticalFK.S07.P5_7a) (h20 : CriticalFK.S02.CLE4SphereLaw) (h21 : CriticalFK.S10.P6_1) (h22 : CriticalFK.S08.P5_9) (h23 : CriticalFK.S48.LengthAgreement) (h24 : CriticalFK.S43.U6_1a_signs) :
    CriticalFK.P1979.UnitRealizedSome :=
  UnitRealizedSome_closed h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 (P1963.Gap1_of h24 h20 h22 h21 h23)

end CriticalFK.P1979
#print axioms CriticalFK.P1979.UnitRealizedSome_final
