import CriticalFK.P45LateVisits
import CriticalFK.P45SHLimit
import CriticalFK.P45Remainder
import CriticalFK.P45Positive
import CriticalFK.P41Brownian

/-! The unconditional B4--B6 Brownian statements. -/
namespace CriticalFK.P45

theorem B4_Survival_of : S31.B4_Survival :=
  survival_of_killedDensity P41.B2_KilledDensity_of

theorem B4_LateVisits_of : S31.B4_LateVisits :=
  lateVisits_of_weighted P41.B2_KilledDensity_of P41.B2_LateVisits_of

theorem B4_SHLimit_of : S31.B4_SHLimit :=
  shLimit_of_joint_late P41.B3_JointLimit_of B4_LateVisits_of

theorem B6_Positive_of : S31.B6_Positive :=
  positive_of_harmonic_late P41.B1_Harmonic_of P41.B2_LateVisits_of

end CriticalFK.P45
