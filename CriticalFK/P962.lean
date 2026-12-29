import CriticalFK.P962Node
import CriticalFK.P962Marks
import CriticalFK.P551Plan

/-! P962: Gap1 of the plan P551. -/
namespace CriticalFK.P962

theorem Gap1_of : CriticalFK.P551.Gap1 := fun _ y c P unit =>
  ⟨callerMode_measurable y c, callerTree_measurable y c P unit,
    (fresh_disc y c.disk c.positive).measurable id,
    fun u => callerTree_marks y _ u c P unit⟩

end CriticalFK.P962
