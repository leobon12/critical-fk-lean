import CriticalFK.P1817Fair
import CriticalFK.P1758Plan

/-! P1817: `P1758.Gap2` (the colour of the first mark is a fair coin), with the hypothesis `P1816.MixedPair (inputLaw x)`. -/
noncomputable section
namespace CriticalFK.P1817

/-- **`P1758.Gap2`.** -/
theorem Gap2_of (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1758.Gap2 := FairColour_of h9

end CriticalFK.P1817
#print axioms CriticalFK.P1817.Gap2_of
