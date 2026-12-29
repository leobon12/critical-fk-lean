import CriticalFK.P661Marks
import CriticalFK.P660Law

/-! P661: `FanNodes` is the theorem `P660.node_law`. -/
namespace CriticalFK.P661

theorem fanNodes : FanNodes := by
  intro Ω Z _ _ _ _ T Φ h a
  exact P660.node_law h a

end CriticalFK.P661

#print axioms CriticalFK.P661.fanNodes
