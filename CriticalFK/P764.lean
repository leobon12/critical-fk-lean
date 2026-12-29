import CriticalFK.P764Core
import CriticalFK.P469Plan
import CriticalFK.P727
import CriticalFK.P728
import CriticalFK.P729
import CriticalFK.P731Root
import CriticalFK.P463Transport

/-! **`P469.Gap1`**: raw births match the discoveries of the nested path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P764
open S44 P468 P469

theorem Gap1_of (hM : CriticalFK.S44.CritMap_exists) (hO : CriticalFK.S44.Q13_loops) :
    CriticalFK.P469.Gap1 := by
  intro hL hB _ hScale _ hC hR c l hl
  filter_upwards [P727.Gap1_of hM hO c l hl, P728.Gap2_of hL hB hScale c l hl,
    P729.Gap3_of P463.Q13_transport_of hL c l hl, hC c l hl, hR.1 c l hl] with u h1 h2 h3 h4 h5
  filter_upwards [h1, h2, h3, h4, h5] with w g N t ch ro
  obtain ⟨ω, T⟩ := t
  intro v hv hreg
  refine Sample.birthData ⟨g, N, ch.1, ch.2, ?_, ?_, hv, hreg⟩
  · intro s σ j n k hj hn hk
    exact ro s σ j n k hj hn hk boundaryMass (boundaryMass_invariant 2)
  · intro s σ n hn j raw hj he
    by_cases hp : Even σ.length
    · simpa only [hp, decide_true] using raw_positive_root g T N hn hp hj he
    · simpa only [hp, decide_false] using P731.Gap5_of w.1 _ _ ω g T N s σ n hn hp j raw hj he

end CriticalFK.P764
#print axioms CriticalFK.P764.Gap1_of
