import CriticalFK.P1975Cells
import CriticalFK.P1975Laws
import CriticalFK.P1944Plan

/-! P1975: **`P1944.Gap2`**: the fresh children below a birth are the new pieces of the rays from its source to its targets. -/

theorem CriticalFK.P1975.Gap2_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q17_return) (h5 : CriticalFK.S44.Q17_clock) (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S44.R_coupling) (h9 : CriticalFK.S44.R_marked) (h10 : CriticalFK.S44.P5_3_mixed) (h11 : CriticalFK.S44.Q13_grid)
    (h12 : CriticalFK.S09.LabelInput_critical) (h13 : CriticalFK.S44.Q16_source) (h14 : CriticalFK.S44.R_jumpNodes)
    (h15 : CriticalFK.S44.Q13_fork) (h16 : CriticalFK.S44.R_lists) (h17 : CriticalFK.S44.Q13_target) : CriticalFK.P1944.Gap2 :=
  fun hC => (CriticalFK.P1975.nodes_ae h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hC).mono
    fun _ N _ hB => CriticalFK.P1975.family_of N hB

#check @CriticalFK.P1975.Gap2_of
#print axioms CriticalFK.P1975.Gap2_of
