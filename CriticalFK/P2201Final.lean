import CriticalFK.P2201

/-! P2201, the end: `P2025.Gap3` with the corrected `P1622.TwinPieces`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
namespace CriticalFK.P2201
open I01 P1998 P2025

/-- **`P2025.Gap3`**: the interfaces created by rings, slices of rings and slices of the central ring convert between twin blocks. -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2025.Gap3 := by
  intro κ κ' Ω Ω' _ _ x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A _ μ q hμ hq g1 g2 hf
  filter_upwards [Gap3N_of h1 h3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ht hr z a K U ha hK hU A μ q hμ hq g1 g2 hf] with i k e e' hp hn hT hS hC
  exact k e e' hp hn hT hS hC hp.1.2.2

end CriticalFK.P2201
#print axioms CriticalFK.P2201.Gap3_of
