import CriticalFK.P801Reader
import CriticalFK.P1015Final
import CriticalFK.P1016
import CriticalFK.P1017Plan
import CriticalFK.P1024Final
import CriticalFK.P1025Final
import CriticalFK.P1069Final
import CriticalFK.P1080Final
import CriticalFK.P1182Short
import CriticalFK.P1310

/-! The last join of Section 6: the reconstruction U6.1b and Proposition 6.1 from the closed lemmas of the plan P801.
`S10.FairExists` (P644: the mean of a coupling over the two symmetries of the field) is the only input which is no named
step of its own. -/
namespace CriticalFK.P801

theorem Gap15_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) (h10 : CriticalFK.S02.CLE4SphereLaw) (h11 : CriticalFK.S10.U6_1c_disk) :
    CriticalFK.P801.Gap15 :=
  P1017.Gap15_plan P1069.Gap1_of (P1182.Gap2_short P1310.Gap2_of (P1080.Gap1_of h10) P1021.Gap6_of P1022.Gap7_of
    P1023.Gap8_of (P1024.Gap9_of h2 h3 h4 h5 h6 h7 h8 h9) (WholePlaneMobius_of h1 h2 h3 h4 h5 h6 h7 h8 h9) h11
    (fun _ _ h => h))

theorem U6_1b_after (hFair : CriticalFK.S10.FairExists) (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) (h10 : CriticalFK.S02.CLE4SphereLaw) (h11 : CriticalFK.S10.U6_1c_disk)
    (h12 : CriticalFK.S10.U6_1c_removal) : CriticalFK.S10.U6_1b :=
  U6_1b_plan h1 (WholePlaneMobius_of h1 h2 h3 h4 h5 h6 h7 h8 h9) h11 h12 hFair P1012.Gap1_of (P1019.Gap3_of h2)
    P1020.Gap5_of P1021.Gap6_of P1022.Gap7_of P1023.Gap8_of (P1024.Gap9_of h2 h3 h4 h5 h6 h7 h8 h9)
    (P1013.Gap10_of h10) (P1025.Gap11_of h10)

theorem P6_1_local_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) (h10 : CriticalFK.S02.CLE4SphereLaw) (h11 : CriticalFK.S10.U6_1c_disk)
    (h12 : CriticalFK.S10.U6_1c_removal) (h13 : CriticalFK.S10.U6_1b) (h14 : CriticalFK.S10.U6_1h) :
    CriticalFK.S10.P6_1_local :=
  P6_1_local_plan h1 h13 h14 h11 h12 P1012.Gap1_of (P1019.Gap3_of h2) P1020.Gap5_of (P1013.Gap10_of h10)
    P1015.Gap13_of (Gap15_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)

theorem P6_1_geometry_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) (h10 : CriticalFK.S02.CLE4SphereLaw) (h11 : CriticalFK.S10.U6_1c_disk)
    (h12 : CriticalFK.S10.U6_1c_removal) (h13 : CriticalFK.S10.U6_1b) (h14 : CriticalFK.S10.U6_1h) :
    CriticalFK.S10.P6_1_geometry :=
  P6_1_geometry_plan h1 h13 h14 h11 h12 P1012.Gap1_of (P1019.Gap3_of h2) P1020.Gap5_of (P1013.Gap10_of h10)
    P1016.Gap14_of (Gap15_of h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11)

#print axioms U6_1b_after
#print axioms P6_1_local_of
#print axioms P6_1_geometry_of

end CriticalFK.P801
