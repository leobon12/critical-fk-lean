import CriticalFK.P456Fam
import CriticalFK.P456DetB

/-! # P456. The nested decomposition of the bridge, all levels -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace CriticalFK.P456

/-- **Nested decomposition of the bridge** from the exponent of the masses and its uniqueness. -/
theorem Q11_nest_of (h1 : CriticalFK.S42.Q10_exponent) (h2 : CriticalFK.S42.Q10_unique) : CriticalFK.S42.Q11_nest := by
  intro n1 n3 c μ M Q B hm hμ _ hb hQ hB
  refine ⟨Nn, family h1 h2 hμ hm hb hQ hB, ?_⟩
  filter_upwards [ae_nodes h1 h2 hμ hm hb (ae_GP h1 h2 hμ hm hb)] with e he
  exact det he

end CriticalFK.P456
