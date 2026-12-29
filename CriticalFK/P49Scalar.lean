import CriticalFK.P49ScalarConvergence
import CriticalFK.P49AreaConvergence

namespace CriticalFK.P49

/-- The round correction and the two convergence assertions use only the
unweighted cylinder coupling. -/
theorem U2_4_Scalar_of (hE : CriticalFK.S01.E2_5)
    (hL : CriticalFK.S01.U2_1_Lateral) (h25 : CriticalFK.S01.L2_5) :
    CriticalFK.S01.U2_4_Scalar := by
  obtain ⟨hm, hr, hs⟩ := scalar_representation_clauses hE hL h25
  exact ⟨hm, hr, hs, subcritical_field_inMeasure hL h25,
    subcritical_area_inMeasure hE h25⟩

end CriticalFK.P49
