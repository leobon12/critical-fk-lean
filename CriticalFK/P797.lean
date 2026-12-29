import CriticalFK.P617Plan
import CriticalFK.P797Core

/-! P797: `P617.Gap8`, the homogeneous measures on the positive reals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P797

theorem Gap8_of : CriticalFK.P617.Gap8 :=
  fun _ h hs => classify h.1 h.2.1 h.2.2 hs

#print axioms Gap8_of
end CriticalFK.P797
