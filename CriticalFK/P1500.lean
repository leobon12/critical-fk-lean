import CriticalFK.P1500Small
import CriticalFK.P1500Loss
import CriticalFK.P578Plan

/-! Third piece of the plan for L10.15: small moves and one loss. -/
namespace CriticalFK.P1500

theorem Gap3_of : CriticalFK.P578.Gap3 := ⟨small_mass, loss_mass⟩

end CriticalFK.P1500
