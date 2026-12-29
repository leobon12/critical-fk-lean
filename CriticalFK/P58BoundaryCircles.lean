import CriticalFK.P58BoundaryDomination
import CriticalFK.P58BoundaryCauchy
import CriticalFK.P58BoundaryBadMass
import CriticalFK.P58BoundaryAdditive
import CriticalFK.P58BoundaryRemainder
import CriticalFK.P57BoundaryCircles

namespace CriticalFK.P58

/-- Line-integrable domination of all boundary pair moments. -/
theorem S32_C3_Domination_of : CriticalFK.S32.C3_Domination :=
  Boundary.domination_of_factorization_nearPairs
    P57.S32_C1_Factorization_of P57.S32_C2_NearPairs_of

/-- Boundary L2 Cauchy bounds with arbitrary positive slack. -/
theorem S32_C4_L2Cauchy_of : CriticalFK.S32.C4_L2Cauchy :=
  Boundary.l2Cauchy_of_farLimits_domination P57.S32_C1_FarLimits_of S32_C3_Domination_of

/-- Strict-ceiling decomposition and uniform boundary bad-mass means. -/
theorem S32_D2_BadMass_of : CriticalFK.S32.D2_BadMass :=
  Boundary.badMass_of_splitting_lateVisits P56.A2_BrownianSplitting_of
    P41.B2_LateVisits_of P45.B4_LateVisits_of

/-- Uniform estimate for the killed boundary additive mass. -/
theorem S32_D3_KilledAdditive_of : CriticalFK.S32.D3_KilledAdditive :=
  Boundary.killedAdditive_of_splitting_survival P56.A2_BrownianSplitting_of P45.B4_Survival_of

/-- The boundary remainder vanishes in mean after killing. -/
theorem S32_D4_SubcriticalRemainder_of : CriticalFK.S32.D4_SubcriticalRemainder :=
  Boundary.subcriticalRemainder_of_splitting P56.A2_BrownianSplitting_of

end CriticalFK.P58
