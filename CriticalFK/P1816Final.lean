import CriticalFK.P1816Chance
import CriticalFK.P1758Plan

/-! P1816: `P1758.Gap1` (exact chances of the central loop), with the hypothesis `P1816.MixedPair (inputLaw x)`. -/
noncomputable section
namespace CriticalFK.P1816

/-- **`P1758.Gap1`.** -/
theorem Gap1_of : CriticalFK.P1758.Gap1 := CentralChance_of

end CriticalFK.P1816
#print axioms CriticalFK.P1816.Gap1_of
