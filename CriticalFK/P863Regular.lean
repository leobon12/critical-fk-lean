import CriticalFK.P863Few
import CriticalFK.P863Many

/-! P863: a planar Jordan trace is regular if and only if only countably many parameters
of the loop lie in no good rational interval. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P863
open ST3

variable {η : ParametrizedLoop}

theorem regular_iff (hη : Function.Injective η) :
    P614.Regular (pt ⁻¹' range η) ↔ {t | (η, t) ∈ Bad}.Countable :=
  ⟨countable_of_regular hη, regular_of_countable hη⟩

end CriticalFK.P863
