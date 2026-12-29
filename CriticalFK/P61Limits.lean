import CriticalFK.P61CellControl
import CriticalFK.P61NoAtoms
import CriticalFK.P61PositiveProbability
import CriticalFK.P61LocalComparison
import CriticalFK.P61Scaling
import CriticalFK.P61FullSupport
import CriticalFK.P59Limits

/-! P61: all six part-F statements, with the earlier inputs discharged. -/
namespace CriticalFK.P61

/-- Finite cells with total overlap at most one, summing bad masses first. -/
theorem F0_CellControl_of : CriticalFK.S31.F0_CellControl :=
  F0_CellControl_from_inputs P58.C3_Domination_of P58.D2_BadMass_of P59.E2_Derivative_of

/-- One conull event excludes atoms at every point. -/
theorem F1_NoAtoms_of : CriticalFK.S31.F1_NoAtoms :=
  F1_NoAtoms_from_inputs F0_CellControl_of P58.D1_Ceilings_of

/-- A positive killed mean cannot disappear into rare events. -/
theorem F2_PositiveProbability_of : CriticalFK.S31.F2_PositiveProbability :=
  F2_PositiveProbability_from_inputs P41.B1_Harmonic_of P58.C3_Domination_of
    P58.D2_BadMass_of P59.E5_WeightedJoint_of

/-- Independent inner zero-boundary fields transfer positivity to the parent. -/
theorem F2_LocalComparison_of : CriticalFK.S31.F2_LocalComparison :=
  F2_LocalComparison_from_inputs P59.E4_NearCritical_of

/-- Radius-normalized critical area has scaling exponent four. -/
theorem F2_Scaling_of : CriticalFK.S31.F2_Scaling :=
  F2_Scaling_from_inputs P59.E4_NearCritical_of

/-- One conull event gives positivity on every nonempty interior open set. -/
theorem F3_FullSupport_of : CriticalFK.S31.F3_FullSupport :=
  F3_FullSupport_from_inputs F2_PositiveProbability_of F2_LocalComparison_of F2_Scaling_of

end CriticalFK.P61

#print axioms CriticalFK.P61.F0_CellControl_of
#print axioms CriticalFK.P61.F1_NoAtoms_of
#print axioms CriticalFK.P61.F2_PositiveProbability_of
#print axioms CriticalFK.P61.F2_LocalComparison_of
#print axioms CriticalFK.P61.F2_Scaling_of
#print axioms CriticalFK.P61.F3_FullSupport_of
