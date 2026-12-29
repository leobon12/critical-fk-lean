import CriticalFK.P229Comparison
import CriticalFK.P229ClockMain

/-! P229: the five theorems with their exact types, and their axioms. -/
namespace CriticalFK.P229

example : CriticalFK.S11.U6_lengthReadout_coverage := U6_lengthReadout_coverage_of
example : CriticalFK.S11.U6_clockReadout := U6_clockReadout_of
example : CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.CritMap_exists →
    CriticalFK.S11.U6_clockReadout_callers := U6_clockReadout_callers_of
example : CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.CritMap_exists →
    CriticalFK.S11.U6_lengthReadout_comparison := U6_lengthReadout_comparison_of
example : CriticalFK.S07.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.CritMap_exists →
    CriticalFK.S11.U6_lengthReadout := U6_lengthReadout_of

end CriticalFK.P229

#print axioms CriticalFK.P229.U6_lengthReadout_coverage_of
#print axioms CriticalFK.P229.U6_lengthReadout_comparison_of
#print axioms CriticalFK.P229.U6_lengthReadout_of
#print axioms CriticalFK.P229.U6_clockReadout_of
#print axioms CriticalFK.P229.U6_clockReadout_callers_of

example : CriticalFK.S07.P5_7_repaired = CriticalFK.S07.P5_7 := rfl
