import CriticalFK.P457Same
import CriticalFK.P457Above
import CriticalFK.P457Law

/-! # P457, assembly. The beads shrink along the bridge -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P457
open S42

/-- **The beads shrink** along the bridge, for every nested decomposition into excursions (`Above`). No hypotheses. -/
theorem shrink_of : Q11_shrink' := by
  intro n1 n3 c μ M hm hμ _ hM
  filter_upwards [bridge_noLink hm.meas1 hμ hM] with q hq N h0 hF hT hA
  exact shrinks_of_noLink (a := q.1.1) (T := q.1.2) q.2.property h0 hF hT hA hq

end CriticalFK.P457
