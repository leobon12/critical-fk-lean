import CriticalFK.P1121Side
import CriticalFK.P1076Plan

/-! `P1076.Gap1`, from the theorem on exterior sides in `P1121Side`. -/
set_option autoImplicit false
namespace CriticalFK.P1121

theorem Gap1_of : CriticalFK.P1076.Gap1 :=
  fun hF _ hB _ hW hp _ hu => exterior_side hF hB hW hp hu

#print axioms Gap1_of
end CriticalFK.P1121
