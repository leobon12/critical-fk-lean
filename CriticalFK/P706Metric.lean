import CriticalFK.P266Remark
import CriticalFK.S02StatementsCompatibility

/-! The two selected local rules agree on each buffered critical sphere chart. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P706

/-- Whole-window comparison, hence simultaneous comparison at every pair of endpoints.
The empty chart is included in the general comparison theorem. -/
theorem SphereLocalMetricBridge_of : S02.SphereLocalMetricBridge := by
  intro ξ D hD U hU
  filter_upwards [P266.rules_agree_crit P266.limit_law.1 P266.limit_law.2
    (P03.localMetric_DGLocalRule P02.L2_10_of ξ D hD U)
    (P03.dgLocal_rule P02.L2_10_of ξ D hD U) hU] with s hs x y
  exact congrFun hs (x, y)

#print axioms SphereLocalMetricBridge_of

end CriticalFK.P706
