import CriticalFK.P59Existence
import CriticalFK.P59Weighted
import CriticalFK.P58Circles
import CriticalFK.P42Subcritical

/-! P59: the six frozen limit statements, with every earlier input discharged. -/
namespace CriticalFK.P59

/-- Joint additive vanishing, including the critical endpoint. -/
theorem E0_JointAdditiveZero_of : S31.E0_JointAdditiveZero :=
  E0_JointAdditiveZero_from_inputs P56.A3_Regularity_of P56.A3_Masses_of
    P58.D1_Ceilings_of P58.D3_KilledAdditive_of

/-- A measurable, locally finite positive measure common to all compact tests. -/
theorem E1_Existence_of : S31.E1_Existence :=
  E1_Existence_from_inputs P56.A3_Regularity_of P56.A3_Masses_of P58.C4_L2Cauchy_of
    P58.D1_Ceilings_of P58.D2_BadMass_of E0_JointAdditiveZero_of
    P58.D4_SubcriticalRemainder_of P42.U2_1_Subcritical_of

/-- The actual total selector is the derivative limit. -/
theorem E2_Derivative_of : S31.E2_Derivative :=
  E2_Derivative_from_inputs E1_Existence_of

/-- Seneta–Heyde convergence with the exact normalization and additive zero. -/
theorem E3_SH_of : S31.E3_SH :=
  E3_SH_from_inputs E1_Existence_of

/-- The full left-hand limit of the genuine subcritical area measures. -/
theorem E4_NearCritical_of : S31.E4_NearCritical :=
  E4_NearCritical_from_inputs E1_Existence_of P42.U2_1_Subcritical_of

/-- The fixed-b joint limit has no residual ceiling-exception term. -/
theorem E5_WeightedJoint_of : S31.E5_WeightedJoint :=
  E5_WeightedJoint_from_inputs P56.A3_Masses_of P58.C4_L2Cauchy_of
    P58.D1_Ceilings_of P58.D2_BadMass_of E0_JointAdditiveZero_of
    P41.B0_Weight_of E1_Existence_of

end CriticalFK.P59
