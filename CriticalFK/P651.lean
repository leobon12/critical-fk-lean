import CriticalFK.S48StatementsFan
import CriticalFK.P651Finite
import CriticalFK.P651Limit

/-! P651: rerooting invariance of finite critical disks and their continuum law. -/

namespace CriticalFK.P651

/-- T1: neither the finite critical disk nor the critical loop disk sees its root. -/
theorem RootsFree_of : CriticalFK.S48.RootsFree :=
  ⟨fun k i => boltzmann_reroot k i S03.X,
    fun u => ⟨(measurable_turn u).aemeasurable, turn_law u⟩⟩

end CriticalFK.P651
