import CriticalFK.P2199Plan
import CriticalFK.P2218

/-! P2237: **`P2199.Gap1`**, close slots have close edges on every kind of surface, over every sample space. `P2078.fit` and `P2217.fine_ae` give both properties almost surely for every kind. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P2237
open I01

/-- **`P2199.Gap1`: close slots have close edges, for every kind of surface.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2199.Gap1 := fun _ _ _ _ hy => by
  filter_upwards [P2078.fit h1 h3 hy, P2217.fine_ae h1 h3 hy] with ω a b using P2218.smooth_of a b

end CriticalFK.P2237
#check (CriticalFK.P2237.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2199.Gap1)
#print axioms CriticalFK.P2237.Gap1_of
