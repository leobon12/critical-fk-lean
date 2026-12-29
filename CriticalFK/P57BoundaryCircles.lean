import CriticalFK.P57BoundaryFarLimits
import CriticalFK.P57BoundaryNearPairs
import CriticalFK.P56Circles
import CriticalFK.P45Brownian

/-! Boundary conditioning and two-point estimates. The reusable implication
proofs are in `P57.Boundary`; the completed field and Brownian inputs discharge
all their hypotheses here. -/
namespace CriticalFK.P57

theorem S32_C1_Conditional_of : CriticalFK.S32.C1_Conditional :=
  Boundary.C1_Conditional_of P56.A2_BrownianSplitting_of

theorem S32_C1_Factorization_of : CriticalFK.S32.C1_Factorization :=
  Boundary.C1_Factorization_of P56.A2_BrownianSplitting_of

theorem S32_C1_FarLimits_of : CriticalFK.S32.C1_FarLimits :=
  Boundary.C1_FarLimits_of P56.A2_BrownianSplitting_of
    P41.B3_UniformTail_of P41.B3_JointLimit_of P45.B4_Survival_of P45.B4_SHLimit_of

theorem S32_C2_OnePoint_of : CriticalFK.S32.C2_OnePoint :=
  Boundary.C2_OnePoint_of P56.A1_ExactCovariance_of P56.A2_BrownianSplitting_of
    P41.B0_Measurability_of P41.B1_Harmonic_of P45.B4_Survival_of

theorem S32_C2_NearPairs_of : CriticalFK.S32.C2_NearPairs :=
  Boundary.C2_NearPairs_of P56.A1_ExactCovariance_of P56.A2_BrownianSplitting_of
    P41.B0_Measurability_of P41.B1_Harmonic_of P45.B4_Survival_of

end CriticalFK.P57
