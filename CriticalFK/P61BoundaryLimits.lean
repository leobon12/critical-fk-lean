import CriticalFK.P61BoundaryCellControl
import CriticalFK.P61BoundaryNoAtoms
import CriticalFK.P61BoundaryPositiveProbability
import CriticalFK.P61BoundaryLocalComparison
import CriticalFK.P61BoundaryScaling
import CriticalFK.P61BoundaryFullSupport
import CriticalFK.P58BoundaryCircles
import CriticalFK.P05BoundaryCeilings

/-! P61, boundary part F. The remaining inputs are precisely earlier named
boundary statements; Brownian, circle, domination and ceiling inputs are discharged. -/
namespace CriticalFK.P61

theorem S32_F0_CellControl_of (hE : CriticalFK.S32.E2_Derivative) :
    CriticalFK.S32.F0_CellControl :=
  Boundary.F0_CellControl_from_inputs P58.S32_C3_Domination_of P58.S32_D2_BadMass_of hE

theorem S32_F1_NoAtoms_of (hF : CriticalFK.S32.F0_CellControl) :
    CriticalFK.S32.F1_NoAtoms :=
  Boundary.F1_NoAtoms_from_inputs hF P05.D1_Ceilings_of

theorem S32_F2_PositiveProbability_of (hE : CriticalFK.S32.E5_WeightedJoint) :
    CriticalFK.S32.F2_PositiveProbability :=
  Boundary.F2_PositiveProbability_from_inputs P41.B1_Harmonic_of
    P58.S32_C3_Domination_of P58.S32_D2_BadMass_of hE

theorem S32_F2_LocalComparison_of (hE : CriticalFK.S32.E4_NearCritical) :
    CriticalFK.S32.F2_LocalComparison := Boundary.localComparison hE

theorem S32_F2_Scaling_of (hE : CriticalFK.S32.E4_NearCritical) :
    CriticalFK.S32.F2_Scaling := Boundary.scaling hE

theorem S32_F3_FullSupport_of (hP : CriticalFK.S32.F2_PositiveProbability)
    (hL : CriticalFK.S32.F2_LocalComparison) (hS : CriticalFK.S32.F2_Scaling) :
    CriticalFK.S32.F3_FullSupport := Boundary.F3_FullSupport_from_inputs hP hL hS

end CriticalFK.P61

#print axioms CriticalFK.P61.S32_F0_CellControl_of
#print axioms CriticalFK.P61.S32_F1_NoAtoms_of
#print axioms CriticalFK.P61.S32_F2_PositiveProbability_of
#print axioms CriticalFK.P61.S32_F2_LocalComparison_of
#print axioms CriticalFK.P61.S32_F2_Scaling_of
#print axioms CriticalFK.P61.S32_F3_FullSupport_of
