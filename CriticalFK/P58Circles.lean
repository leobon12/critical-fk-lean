import CriticalFK.P58Domination
import CriticalFK.P58Cauchy
import CriticalFK.P58BadMass
import CriticalFK.P58Additive
import CriticalFK.P58Remainder
import CriticalFK.P05Ceiling
import CriticalFK.P56Circles
import CriticalFK.P45Brownian
import CriticalFK.P57Circles

namespace CriticalFK.P58

/-- Integrable pair domination with vanishing diagonal mass. -/
theorem C3_Domination_of : S31.C3_Domination :=
  domination_of_factorization_nearPairs
    (P57.C1_Factorization_of P56.A2_BrownianSplitting_of)
    (P57.C2_NearPairs_of P56.A1_ExactCovariance_of P56.A2_BrownianSplitting_of
      P41.B0_Measurability_of P41.B1_Harmonic_of P45.B4_Survival_of)

/-- The two eventual square bounds, including the zero test. -/
theorem C4_L2Cauchy_of : S31.C4_L2Cauchy :=
  l2Cauchy_of_farLimits_domination
    (P57.C1_FarLimits_of P56.A2_BrownianSplitting_of
      P41.B3_UniformTail_of P41.B3_JointLimit_of P45.B4_Survival_of P45.B4_SHLimit_of)
    C3_Domination_of

/-- Strict ceilings exhaust the field law. -/
theorem D1_Ceilings_of : S31.D1_Ceilings :=
  ceilings_of_ceiling P05.U2_1_Ceiling_proved

/-- Exact decomposition on the strict ceiling and uniform bad-mass means. -/
theorem D2_BadMass_of : S31.D2_BadMass :=
  badMass_of_splitting_lateVisits P56.A2_BrownianSplitting_of
    P41.B2_LateVisits_of P45.B4_LateVisits_of

/-- The uniform killed additive estimate. -/
theorem D3_KilledAdditive_of : S31.D3_KilledAdditive :=
  killedAdditive_of_splitting_survival P56.A2_BrownianSplitting_of P45.B4_Survival_of

/-- The killed fixed-delta remainder vanishes in mean. -/
theorem D4_SubcriticalRemainder_of : S31.D4_SubcriticalRemainder :=
  subcriticalRemainder_of_splitting P56.A2_BrownianSplitting_of

end CriticalFK.P58
