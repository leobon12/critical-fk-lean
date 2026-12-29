import CriticalFK.P1015Plan
import CriticalFK.P1087Parents

/-! P1087: the first gap of the plan P1015. -/
set_option autoImplicit false
namespace CriticalFK.P1087
open S10

theorem Gap1_of : CriticalFK.P1015.Gap1 := by
  intro p h k S T O H
  have hsymm : ∀ {W V : Wall}, SameWall W V → SameWall V W :=
    fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  refine ⟨fun W hW x hx => certificate H.valid_left H.valid_right H.hierarchy_left
    H.hierarchy_right H.isOpen H.contained.1 H.contained.2 hW hx, fun V hV x hx =>
    certificate H.valid_right H.valid_left H.hierarchy_right H.hierarchy_left H.isOpen ?_ ?_ hV hx⟩
  · intro V hV hO
    obtain ⟨W, hW, h⟩ := H.contained.2 V hV hO
    exact ⟨W, hW, hsymm h⟩
  · intro W hW hO
    obtain ⟨V, hV, h⟩ := H.contained.1 W hW hO
    exact ⟨V, hV, hsymm h⟩

end CriticalFK.P1087
