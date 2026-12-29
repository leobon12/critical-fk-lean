import CriticalFK.P1895
import CriticalFK.P1868Plan

/-! `P1868.Gap3` after the repair of `P1759.SignedLocal`: the text is the one of `P1895.Gap3'`. -/
noncomputable section
namespace CriticalFK.P1895

theorem Gap3_of (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.U6_1c_disk) (h4 : CriticalFK.S10.U6_1c_removal) (h5 : CriticalFK.S10.P6_1) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport) (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops) (m7 : CriticalFK.S44.Q13_dense) : CriticalFK.P1868.Gap3 :=
  Gap3'_of h1 h2 h3 h4 h5 m1 m2 m3 m4 m5 m6 m7

end CriticalFK.P1895
#print axioms CriticalFK.P1895.Gap3_of
