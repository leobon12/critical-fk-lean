import CriticalFK.P475Good
import CriticalFK.P463Readout

/-! The two equations for which P463, P475, P977, P997 and P1042 waited; true for the definitions. -/
namespace CriticalFK.P475

theorem lengthReadout_two_of : LengthReadoutTwo := fun d g => S05.lengthReadout_two d g

theorem outside_of : P463.Outside := fun U z hz => by
  unfold S05.componentChart; split_ifs
  · unfold S05.radialExtension; rw [ite_eq_right (not_lt.2 hz.le), ite_eq_right hz.ne']
  · rfl

end CriticalFK.P475
