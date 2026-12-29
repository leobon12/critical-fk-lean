import CriticalFK.P59BoundaryExistence
import CriticalFK.P59BoundaryWeighted
import CriticalFK.P58BoundaryCircles
import CriticalFK.P56Boundary
import CriticalFK.P05BoundaryCeilings

/-! The six boundary limit statements, with all earlier inputs discharged. -/
namespace CriticalFK.P59

/-- Full joint additive vanishing, including the critical log-time endpoint. -/
theorem S32_E0_JointAdditiveZero_of : S32.E0_JointAdditiveZero :=
  Boundary.E0_JointAdditiveZero_from_inputs P56.A3_Regularity_of P56.C0_Masses_of
    P05.D1_Ceilings_of P58.S32_D3_KilledAdditive_of

/-- One measurable locally finite positive line measure for all compact tests. -/
theorem S32_E1_Existence_of : S32.E1_Existence :=
  Boundary.E1_Existence_from_inputs P56.A3_Regularity_of P56.C0_Masses_of
    P58.S32_C4_L2Cauchy_of P05.D1_Ceilings_of P58.S32_D2_BadMass_of
    S32_E0_JointAdditiveZero_of P58.S32_D4_SubcriticalRemainder_of P56.R_Subcritical_of

/-- The actual total selector is the measurable signed derivative limit. -/
theorem S32_E2_Derivative_of : S32.E2_Derivative :=
  Boundary.E2_Derivative_from_inputs S32_E1_Existence_of

/-- Seneta–Heyde convergence with normalization √(2/π) and additive zero. -/
theorem S32_E3_SH_of : S32.E3_SH :=
  Boundary.E3_SH_from_inputs S32_E1_Existence_of

/-- The full left-hand limit of the genuine subcritical line chaos. -/
theorem S32_E4_NearCritical_of : S32.E4_NearCritical :=
  Boundary.E4_NearCritical_from_inputs S32_E1_Existence_of P56.R_Subcritical_of

/-- The fixed-b weighted joint limit, with no residual ceiling exception. -/
theorem S32_E5_WeightedJoint_of : S32.E5_WeightedJoint :=
  Boundary.E5_WeightedJoint_from_inputs P56.C0_Masses_of P58.S32_C4_L2Cauchy_of
    P05.D1_Ceilings_of P58.S32_D2_BadMass_of S32_E0_JointAdditiveZero_of
    P41.B0_Weight_of S32_E1_Existence_of

end CriticalFK.P59
