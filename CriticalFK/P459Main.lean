import CriticalFK.P459Corner
import CriticalFK.P459Pair
import CriticalFK.P459Mix

/-! # P459: `S42.Q11_corner` and `S42.Q12_pair` -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

/-- **`S42.Q11_corner`.** -/
theorem Q11_corner_of (h1 : CriticalFK.S42.Q11_masses) (h2 : CriticalFK.S42.Q11_bridge) (h3 : CriticalFK.S42.Q11_pair)
    (h4 : CriticalFK.S42.Q11_nest) (h5 : CriticalFK.S42.Q11_shrink) (h6 : CriticalFK.S42.Q10_exist) : CriticalFK.S42.Q11_corner := by
  refine corner_core h1 h2 h3 h6 fun n1 n3 c μ M Q B a1 a2 a3 a4 a5 a6 => ?_
  obtain ⟨N, hF, hN⟩ := h4 n1 n3 c μ M Q B a1 a2 a3 a4 a5 a6
  refine ⟨N, hF, ?_⟩
  filter_upwards [hN, h5 n1 n3 c μ M a1 a2 a3 a4, hF.top] with q hq hs ht
  exact ⟨hq.1, hq.2.1, hs (N q) (ht ()) hq.2.1 hq.2.2.1 hq.2.2.2, hq.2.2.1⟩

/-- **`S42.Q12_pair`.** -/
theorem Q12_pair_of (h1 : CriticalFK.S42.Q11_corner) (h2 : CriticalFK.S42.Q12_canonical) (h3 : CriticalFK.S42.Q12_unique)
    (h4 : CriticalFK.S42.Q12_read) : CriticalFK.S42.Q12_pair :=
  pair_core cornerMix_zero h1 h2 h3 h4

end CriticalFK.P459
