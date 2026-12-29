import CriticalFK.P801Last
import CriticalFK.P644Fair

/-! Section 6, Proposition 6.1 and U6.1b from named steps only: the coupling which respects both symmetries comes from P644. -/
namespace CriticalFK.P801

theorem U6_1b_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S43.U6_1a_signs)
    (h3 : CriticalFK.S44.Q13_chart) (h4 : CriticalFK.S44.Q13_fresh) (h5 : CriticalFK.S44.Q13_transport)
    (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_trunk) (h8 : CriticalFK.S44.Q13_loops)
    (h9 : CriticalFK.S44.Q13_dense) (h10 : CriticalFK.S02.CLE4SphereLaw) (h11 : CriticalFK.S10.U6_1c_disk)
    (h12 : CriticalFK.S10.U6_1c_removal) : CriticalFK.S10.U6_1b :=
  U6_1b_after (P644.FairExists_of h10) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

#print axioms U6_1b_of

end CriticalFK.P801
