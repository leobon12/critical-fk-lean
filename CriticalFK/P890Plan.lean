import CriticalFK.P890Completion
import CriticalFK.P890Exhaustion

/-! The two independent measure-theoretic tasks remaining in P719.Gap3. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P890
open S49 ST3 P719

/-- Extend the root and cell identities to the failure indicators.
Construct the SFinite mixture of coreLaw over positive perimeters using
E1_marks and area_window_bound. Choose a Borel representative and Borel
null envelope for each failure under this one mixture. RoundLaw.outer
transfers the envelope to the root; null_lengths and cells transfer it
to each cell. P890Completion supplies generic integral-extension lemmas. -/
def Gap1 : Prop := Extension

/-- Prove one localized square-contraction step, assuming FailureLaws.
Split the marked integral over At using E2_reach and RoundLaw.mcell.
Propagates kills even-cell failures by the lower-depth hypotheses;
bound odd cells by C times their squared perimeters using null_lengths.
Use tsum_lintegral_le (no individual cell measurability is required),
Contracts and RoundLaw.whole, then extract the a.e. bound from bounded
perimeter tests and mass_meas. -/
def Gap2 : Prop := Step

theorem Gap3_plan (g1 : Gap1) (g2 : Gap2) : CriticalFK.P719.Gap3 :=
  Gap3_outline g1 g2 exhaustion_of

end CriticalFK.P890

#print axioms CriticalFK.P890.Gap3_plan
