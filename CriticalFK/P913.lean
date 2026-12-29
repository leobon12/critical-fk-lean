import CriticalFK.P913Resolve
import CriticalFK.P658Plan

/-! P913: the seventh piece of the plan of P658. -/
namespace CriticalFK.P913

theorem Gap7_of : CriticalFK.P658.Gap7 := fun hmesh _ => resolution hmesh

#print axioms Gap7_of
end CriticalFK.P913
