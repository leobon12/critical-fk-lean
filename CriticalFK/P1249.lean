import CriticalFK.P1249Data
import CriticalFK.P1209Plan

/-! P1249: **the joint mean is bounded near the pole when both sides contain it**
(`CriticalFK.P1209.Gap1`). -/
set_option autoImplicit false
namespace CriticalFK.P1249

/-- **`P1209.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1209.Gap1 := fun _ _ _ _ _ _ hm => meeting_bdd hm

end CriticalFK.P1249
