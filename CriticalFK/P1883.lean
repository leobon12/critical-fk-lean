import CriticalFK.P1801Plan
import CriticalFK.P1883Cover
import CriticalFK.P1883Zero

/-! P1883: **`P1801.Gap1`**: every slot which a caller meets is a label of a source interface, and the position 0 of a source passes over. -/
noncomputable section
namespace CriticalFK.P1883

theorem Gap1_of : CriticalFK.P1801.Gap1 := fun _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ hN hS => ⟨cover_of hN, zero_of hN hS⟩

end CriticalFK.P1883
#print axioms CriticalFK.P1883.Gap1_of
