import CriticalFK.P1894Main
import CriticalFK.P1868Plan

/-! P1894: **`P1868.Gap2`**, the pool of the directions, from the named earlier steps. -/
namespace CriticalFK.P1894

/-- **`P1868.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S43.U6_1a_signs) (h2 : CriticalFK.S02.CLE4SphereLaw) (h3 : CriticalFK.S10.U6_1c_disk) (h4 : CriticalFK.S10.U6_1c_removal)
    (h5 : CriticalFK.S10.P6_1) (m1 : CriticalFK.S44.Q13_chart) (m2 : CriticalFK.S44.Q13_fresh) (m3 : CriticalFK.S44.Q13_transport)
    (m4 : CriticalFK.S44.CritMap_exists) (m5 : CriticalFK.S44.Q13_trunk) (m6 : CriticalFK.S44.Q13_loops) (m7 : CriticalFK.S44.Q13_dense) :
    CriticalFK.P1868.Gap2 :=
  pools h1 h2 h3 h4 h5 m1 m2 m3 m4 m5 m6 m7

end CriticalFK.P1894
#print axioms CriticalFK.P1894.Gap2_of
