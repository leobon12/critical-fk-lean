import CriticalFK.P1209Plan
import CriticalFK.P1250Bound

/-! P1250: **the deterministic bound if a point lies in neither side**, `P1209.Gap2`. -/
noncomputable section
set_option autoImplicit false
namespace CriticalFK.P1250

/-- **The piece `Gap2` of the plan of P1209.** -/
theorem Gap2_of : CriticalFK.P1209.Gap2 := by
  rintro W W₂ s s₂ k n k' n' c e v z h ⟨p, hp, hp₂⟩
  exact bound h.valid h.valid₂ h.chart h.chart₂ h.mem h.harm h.bdd h.small hp hp₂

#print axioms Gap2_of

end CriticalFK.P1250
