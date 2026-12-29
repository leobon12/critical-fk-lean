import CriticalFK.P1066
import CriticalFK.P1063
import CriticalFK.P1064Final
import CriticalFK.P1065Final

/-! `P1018.Gap4`: the small common cells, from the three proved parts. -/
namespace CriticalFK.P1066

theorem Gap4_of
    (h1 : CriticalFK.S44.Q13_chart) (h2 : CriticalFK.S44.Q13_fresh)
    (h3 : CriticalFK.S44.Q13_transport) (h4 : CriticalFK.S44.CritMap_exists)
    (h5 : CriticalFK.S44.Q13_trunk) (h6 : CriticalFK.S44.Q13_loops)
    (h7 : CriticalFK.S44.Q13_dense) : CriticalFK.P1018.Gap4 :=
  Gap4_of_gaps P1063.Gap1_of (P1064.Gap2_of h1 h2 h3 h4 h5 h6 h7) P1065.Gap3_of

#print axioms Gap4_of

end CriticalFK.P1066
