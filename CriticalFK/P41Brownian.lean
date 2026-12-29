import CriticalFK.P41LateVisits
import CriticalFK.P41JointLimit

/-! The complete, unconditional B0--B3 Brownian core. -/
namespace CriticalFK.P41

theorem B3_UniformTail_of : S31.B3_UniformTail :=
  uniformTail_of_lateVisits B2_LateVisits_of

theorem B3_JointLimit_of : S31.B3_JointLimit :=
  jointLimit_of_uniformTail B3_UniformTail_of

end CriticalFK.P41
