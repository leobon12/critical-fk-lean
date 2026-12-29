import CriticalFK.S02StatementsSphere
import CriticalFK.S02StatementsSigned
import CriticalFK.P01Topology
import CriticalFK.P02ReferenceCovariance
import CriticalFK.P02Reference
import CriticalFK.P03Removal
import CriticalFK.P03Compactification
import CriticalFK.P05Maximum
import CriticalFK.P05SmallSets

/-! Exact takeover of already finished P01/P02/P03/P05 results. Axioms are checked in S02Audit. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

theorem criticalMetricExists_proved : CriticalMetricExists := P01.exists_critical_metric

theorem criticalLogModulus_proved : CriticalLogModulus := by
  intro ξ D hD Ω _ P _ h hh
  exact P01.critical_log_modulus hD.1 hD.2 P h hh

theorem referenceSimilarity_proved : ReferenceSimilarity := P02.reference_similarity

theorem referenceAllConstants_proved : ReferenceAllConstants := P02.reference_all_constants

theorem U2_16_removal_proved : U2_16_removal := by
  intro X _ hX F hF hloop x y hx hy
  exact P03.finite_removal hX F hF hloop hx hy

theorem compactificationCriterion_proved : CompactificationCriterion := by
  intro Y S _ _ _ j hj hd hsmall hsep hY
  exact P03.compactification j hj hd hsmall hsep hY

theorem maximumFromCovariance_proved : MaximumFromCovariance :=
  @P05.maximum_of_covariance_bounds

theorem U2_18_smallsets_proved : U2_18_smallsets := @P05.stationary_small_sets

end CriticalFK.S02
