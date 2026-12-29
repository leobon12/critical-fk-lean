import CriticalFK.P801Whole
import CriticalFK.P1013Final
import CriticalFK.P1014Final
import CriticalFK.P1018Final
import CriticalFK.P1020Final
import CriticalFK.P1021Final

/-! The nested loops of the whole sphere are invariant under all Möbius maps (Kemppainen and Werner), and the walls of the
prescribed coupling are determined by the field (U6.1h). From the closed lemmas of the plan P801. -/
namespace CriticalFK.P801

theorem WholePlaneMobius_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) : CriticalFK.S43.WholePlaneMobius :=
  WholePlaneMobius_plan h1 P1012.Gap1_of (P1019.Gap3_of h2) P1020.Gap5_of P1021.Gap6_of P1022.Gap7_of P1023.Gap8_of
    (P1018.Gap16_of h3 h4 h5 h6 h7 h8 h9 h2)

theorem U6_1h_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs) (h3 : CriticalFK.S02.CLE4SphereLaw)
    (h4 : CriticalFK.S10.U6_1b) (h5 : CriticalFK.S10.U6_1c_disk) (h6 : CriticalFK.S10.U6_1c_removal) :
    CriticalFK.S10.U6_1h :=
  U6_1h_plan h1 (WholePlane_of h1 h2) h4 h5 h6 P1012.Gap1_of (P1019.Gap3_of h2) P1020.Gap5_of P1021.Gap6_of
    P1022.Gap7_of (P1013.Gap10_of h3) (P1014.Gap12_of h3)

#print axioms WholePlaneMobius_of
#print axioms U6_1h_of

end CriticalFK.P801
