import CriticalFK.P50Main
import CriticalFK.P47Normalization
import CriticalFK.P47Limit
import CriticalFK.P44Coupling
import CriticalFK.P62Local
import CriticalFK.P56Masses
import CriticalFK.P56Regularity
import CriticalFK.P59Existence
import CriticalFK.P59Additive
import CriticalFK.P59SenetaHeyde
import CriticalFK.P59Basic
import CriticalFK.P59Weighted
import CriticalFK.P58Circles
import CriticalFK.P42Subcritical
import CriticalFK.P61NoAtoms
import CriticalFK.P61CellControl
import CriticalFK.P61FullSupport
import CriticalFK.P61PositiveProbability
import CriticalFK.P61LocalComparison
import CriticalFK.P61Scaling
import CriticalFK.P41Harmonic
import CriticalFK.P41Weight
import CriticalFK.F12Reversal

namespace CriticalFK.P35

theorem critical_measure : S01.E2_1 := by
  have a3m := P56.A3_Masses_of
  have a3r := P56.A3_Regularity_of
  have c3 := P58.C3_Domination_of
  have c4 := P58.C4_L2Cauchy_of
  have d1 := P58.D1_Ceilings_of
  have d2 := P58.D2_BadMass_of
  have d3 := P58.D3_KilledAdditive_of
  have d4 := P58.D4_SubcriticalRemainder_of
  have u := P42.U2_1_Subcritical_of
  have e0 := P59.E0_JointAdditiveZero_from_inputs a3r a3m d1 d3
  have e1 := P59.E1_Existence_from_inputs a3r a3m c4 d1 d2 e0 d4 u
  have e3 := P59.E3_SH_from_inputs e1
  have e2 := P59.E2_Derivative_from_inputs e1
  have e4 := P59.E4_NearCritical_from_inputs e1 u
  have f0 := P61.F0_CellControl_from_inputs c3 d2 e2
  have f1 := P61.F1_NoAtoms_from_inputs f0 d1
  have e5 := P59.E5_WeightedJoint_from_inputs a3m c4 d1 d2 e0 P41.B0_Weight_of e1
  have f2 := P61.F2_PositiveProbability_from_inputs P41.B1_Harmonic_of c3 d2 e5
  have f3 := P61.F3_FullSupport_from_inputs f2 (P61.F2_LocalComparison_from_inputs e4) (P61.F2_Scaling_from_inputs e4)
  exact P62.E2_1_of a3m e1 e3 f1 f3

/-- X-meander-slab, page 18: Lemma 2.7. -/
theorem translated_slab_ac : S01.L2_7 :=
  P50.L2_7_of (P47.E2_5_of (P47.L2_5_of critical_measure)) P44.U2_2_Coupling_of

/-- X-drift-reversal, pages 14-15. -/
theorem drift_reversal : S01.U2_2_Reversal := F12.U2_2_Reversal_of

end CriticalFK.P35
