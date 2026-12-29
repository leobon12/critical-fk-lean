import CriticalFK.P56Regularity
import CriticalFK.P56BoundaryMasses
import CriticalFK.P56Splitting
import CriticalFK.P41Brownian
import CriticalFK.P45Brownian
import CriticalFK.P57BoundaryFarLimits
import CriticalFK.P57BoundaryFactorization
import CriticalFK.P56Covariance
import CriticalFK.P41Measurability
import CriticalFK.P41Harmonic
import CriticalFK.P57BoundaryNearPairs
import CriticalFK.P58BoundaryDomination
import CriticalFK.P58BoundaryCauchy
import CriticalFK.P05BoundaryCeilings
import CriticalFK.P41LateVisits
import CriticalFK.P58BoundaryBadMass
import CriticalFK.P58BoundaryAdditive
import CriticalFK.P59BoundaryAdditive
import CriticalFK.P58BoundaryRemainder
import CriticalFK.P56BoundarySubcritical
import CriticalFK.P59BoundaryExistence
import CriticalFK.P59BoundaryBasic
import CriticalFK.P61BoundaryCellControl
import CriticalFK.P61BoundaryNoAtoms
import CriticalFK.P41Weight
import CriticalFK.P59BoundaryWeighted
import CriticalFK.P61BoundaryPositiveProbability
import CriticalFK.P59BoundaryLimits
import CriticalFK.P61BoundaryLocalComparison
import CriticalFK.P61BoundaryScaling
import CriticalFK.P61BoundaryFullSupport
import CriticalFK.P242Chaos
import CriticalFK.P94Moments
import CriticalFK.P96Final
import CriticalFK.P97Whitney
import CriticalFK.P98Limit
import CriticalFK.P98Tilt
import CriticalFK.P99Limit
import CriticalFK.P87Critical
import CriticalFK.P88Main
import CriticalFK.P192Exhaustion

/-! P192: the length of a loop is correct, given the cut identity of P5.9; the boundary measure
input `S04.U4_3_intrinsic_version` is composed here from its finished proofs (P41 to P99, P242). -/
namespace CriticalFK.P192

theorem intrinsic_version_closed : CriticalFK.S04.U4_3_intrinsic_version := by
  have h_S31_A3_Regularity : CriticalFK.S31.A3_Regularity := CriticalFK.P56.A3_Regularity_of
  have h_S32_C0_Masses : CriticalFK.S32.C0_Masses := CriticalFK.P56.C0_Masses_of
  have h_S31_A2_BrownianSplitting : CriticalFK.S31.A2_BrownianSplitting :=
    CriticalFK.P56.A2_BrownianSplitting_of
  have h_S31_B3_UniformTail : CriticalFK.S31.B3_UniformTail := CriticalFK.P41.B3_UniformTail_of
  have h_S31_B3_JointLimit : CriticalFK.S31.B3_JointLimit := CriticalFK.P41.B3_JointLimit_of
  have h_S31_B4_Survival : CriticalFK.S31.B4_Survival := CriticalFK.P45.B4_Survival_of
  have h_S31_B4_SHLimit : CriticalFK.S31.B4_SHLimit := CriticalFK.P45.B4_SHLimit_of
  have h_S32_C1_FarLimits : CriticalFK.S32.C1_FarLimits :=
    CriticalFK.P57.Boundary.C1_FarLimits_of h_S31_A2_BrownianSplitting h_S31_B3_UniformTail h_S31_B3_JointLimit h_S31_B4_Survival h_S31_B4_SHLimit
  have h_S32_C1_Factorization : CriticalFK.S32.C1_Factorization :=
    CriticalFK.P57.Boundary.C1_Factorization_of h_S31_A2_BrownianSplitting
  have h_S31_A1_ExactCovariance : CriticalFK.S31.A1_ExactCovariance :=
    CriticalFK.P56.A1_ExactCovariance_of
  have h_S31_B0_Measurability : CriticalFK.S31.B0_Measurability :=
    CriticalFK.P41.B0_Measurability_of
  have h_S31_B1_Harmonic : CriticalFK.S31.B1_Harmonic := CriticalFK.P41.B1_Harmonic_of
  have h_S32_C2_NearPairs : CriticalFK.S32.C2_NearPairs :=
    CriticalFK.P57.Boundary.C2_NearPairs_of h_S31_A1_ExactCovariance h_S31_A2_BrownianSplitting h_S31_B0_Measurability h_S31_B1_Harmonic h_S31_B4_Survival
  have h_S32_C3_Domination : CriticalFK.S32.C3_Domination :=
    CriticalFK.P58.Boundary.domination_of_factorization_nearPairs h_S32_C1_Factorization h_S32_C2_NearPairs
  have h_S32_C4_L2Cauchy : CriticalFK.S32.C4_L2Cauchy :=
    CriticalFK.P58.Boundary.l2Cauchy_of_farLimits_domination h_S32_C1_FarLimits h_S32_C3_Domination
  have h_S32_D1_Ceilings : CriticalFK.S32.D1_Ceilings := CriticalFK.P05.D1_Ceilings_of
  have h_S31_B2_LateVisits : CriticalFK.S31.B2_LateVisits := CriticalFK.P41.B2_LateVisits_of
  have h_S31_B4_LateVisits : CriticalFK.S31.B4_LateVisits := CriticalFK.P45.B4_LateVisits_of
  have h_S32_D2_BadMass : CriticalFK.S32.D2_BadMass :=
    CriticalFK.P58.Boundary.badMass_of_splitting_lateVisits h_S31_A2_BrownianSplitting h_S31_B2_LateVisits h_S31_B4_LateVisits
  have h_S32_D3_KilledAdditive : CriticalFK.S32.D3_KilledAdditive :=
    CriticalFK.P58.Boundary.killedAdditive_of_splitting_survival h_S31_A2_BrownianSplitting h_S31_B4_Survival
  have h_S32_E0_JointAdditiveZero : CriticalFK.S32.E0_JointAdditiveZero :=
    CriticalFK.P59.Boundary.E0_JointAdditiveZero_from_inputs h_S31_A3_Regularity h_S32_C0_Masses h_S32_D1_Ceilings h_S32_D3_KilledAdditive
  have h_S32_D4_SubcriticalRemainder : CriticalFK.S32.D4_SubcriticalRemainder :=
    CriticalFK.P58.Boundary.subcriticalRemainder_of_splitting h_S31_A2_BrownianSplitting
  have h_S32_R_Subcritical : CriticalFK.S32.R_Subcritical := CriticalFK.P56.R_Subcritical_of
  have h_S32_E1_Existence : CriticalFK.S32.E1_Existence :=
    CriticalFK.P59.Boundary.E1_Existence_from_inputs h_S31_A3_Regularity h_S32_C0_Masses h_S32_C4_L2Cauchy h_S32_D1_Ceilings h_S32_D2_BadMass h_S32_E0_JointAdditiveZero h_S32_D4_SubcriticalRemainder h_S32_R_Subcritical
  have h_S32_E2_Derivative : CriticalFK.S32.E2_Derivative :=
    CriticalFK.P59.Boundary.E2_Derivative_from_inputs h_S32_E1_Existence
  have h_S32_F0_CellControl : CriticalFK.S32.F0_CellControl :=
    CriticalFK.P61.Boundary.F0_CellControl_from_inputs h_S32_C3_Domination h_S32_D2_BadMass h_S32_E2_Derivative
  have h_S32_F1_NoAtoms : CriticalFK.S32.F1_NoAtoms :=
    CriticalFK.P61.Boundary.F1_NoAtoms_from_inputs h_S32_F0_CellControl h_S32_D1_Ceilings
  have h_S31_B0_Weight : CriticalFK.S31.B0_Weight := CriticalFK.P41.B0_Weight_of
  have h_S32_E5_WeightedJoint : CriticalFK.S32.E5_WeightedJoint :=
    CriticalFK.P59.Boundary.E5_WeightedJoint_from_inputs h_S32_C0_Masses h_S32_C4_L2Cauchy h_S32_D1_Ceilings h_S32_D2_BadMass h_S32_E0_JointAdditiveZero h_S31_B0_Weight h_S32_E1_Existence
  have h_S32_F2_PositiveProbability : CriticalFK.S32.F2_PositiveProbability :=
    CriticalFK.P61.Boundary.F2_PositiveProbability_from_inputs h_S31_B1_Harmonic h_S32_C3_Domination h_S32_D2_BadMass h_S32_E5_WeightedJoint
  have h_S32_E4_NearCritical : CriticalFK.S32.E4_NearCritical :=
    CriticalFK.P59.S32_E4_NearCritical_of
  have h_S32_F2_LocalComparison : CriticalFK.S32.F2_LocalComparison :=
    CriticalFK.P61.Boundary.localComparison h_S32_E4_NearCritical
  have h_S32_F2_Scaling : CriticalFK.S32.F2_Scaling :=
    CriticalFK.P61.Boundary.scaling h_S32_E4_NearCritical
  have h_S32_F3_FullSupport : CriticalFK.S32.F3_FullSupport :=
    CriticalFK.P61.Boundary.F3_FullSupport_from_inputs h_S32_F2_PositiveProbability h_S32_F2_LocalComparison h_S32_F2_Scaling
  have h_S04_U4_2_local_chaos : CriticalFK.S04.U4_2_local_chaos :=
    CriticalFK.P242.U4_2_local_chaos_of h_S32_E1_Existence h_S32_F1_NoAtoms h_S32_F3_FullSupport
  have h_S04_L4_2_subcritical : CriticalFK.S04.L4_2_subcritical :=
    CriticalFK.P94.L4_2_subcritical_of
  have h_S04_L4_3_barrier : CriticalFK.S04.L4_3_barrier := CriticalFK.P96.L4_3_barrier_of
  have h_S04_U4_2_whitney : CriticalFK.S04.U4_2_whitney :=
    CriticalFK.P97.U4_2_whitney_from h_S04_L4_2_subcritical h_S04_L4_3_barrier
  have h_S04_U4_2_untilted_limit : CriticalFK.S04.U4_2_untilted_limit :=
    CriticalFK.P98.U4_2_untilted_limit_of h_S04_U4_2_local_chaos h_S04_U4_2_whitney
  have h_S04_U4_2_vanishing_tilt : CriticalFK.S04.U4_2_vanishing_tilt :=
    CriticalFK.P98.U4_2_vanishing_tilt_of h_S04_U4_2_untilted_limit
  have h_S04_L4_4_limit : CriticalFK.S04.L4_4_limit :=
    CriticalFK.P99.L4_4_limit_of h_S04_U4_2_local_chaos h_S04_U4_2_untilted_limit h_S04_U4_2_vanishing_tilt
  have h_S04_U4_3_critical_covariance : CriticalFK.S04.U4_3_critical_covariance :=
    CriticalFK.P87.U4_3_critical_covariance_of h_S04_U4_2_local_chaos
  have h_S04_U4_3_intrinsic_version : CriticalFK.S04.U4_3_intrinsic_version :=
    CriticalFK.P88.U4_3_intrinsic_version_of h_S04_U4_2_local_chaos h_S04_L4_4_limit h_S04_U4_3_critical_covariance
  exact h_S04_U4_3_intrinsic_version

/-- **Counting exhaustion** (page 85), `S09.CountingExhaustion`. -/
theorem CountingExhaustion_of (h1 : CriticalFK.S02.T1_1) (h2 : CriticalFK.S08.P5_9) :
    CriticalFK.S09.CountingExhaustion :=
  exhaustion_of_length h1 h2 (P189.IntrinsicLengthCorrect_of h2 intrinsic_version_closed)

#print axioms intrinsic_version_closed
#print axioms CountingExhaustion_of
end CriticalFK.P192
