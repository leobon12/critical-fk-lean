import CriticalFK.P1022Plan

/-! The private copies of this file are now names for the shared
definitions, so the plan of P1092 ends in `P1022.Gap1` itself. `Round...` is
historical: round disks are stable (`P801.stable_ball`), the class is wider. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1092
open S10 P801 P1022 P203

/-- Ordinary open Euclidean disks. -/
def RoundDisk (D : Window) : Prop :=
  ∃ z : ℂ, ∃ r : ℝ, 0 < r ∧ points D = Metric.ball z r

abbrev RoundInteriorMarkov := @P801.InteriorMarkov

abbrev RoundAdmissiblePair := @P801.AdmissiblePair

abbrev RoundAdmissibleDiskPair := P1022.AdmissibleDiskPair

abbrev RoundRetainedFieldCouplings : Prop := P1022.RetainedFieldCouplings

abbrev RoundGap1 : Prop := P1022.Gap1

end CriticalFK.P1092
