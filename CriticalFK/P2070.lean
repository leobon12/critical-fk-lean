import CriticalFK.P2070Close
import CriticalFK.P2070Birth
import CriticalFK.P2070Heads
import CriticalFK.P2070Ledger
import CriticalFK.P2070Source
import CriticalFK.P2070Rim
import CriticalFK.P2070Consumer

/-! P2070: **`CriticalFK.P1995.Gap5`**, equal local types, from the seven finite pieces and named earlier steps. -/

namespace CriticalFK.P2070

/-- The finite pieces: two codes of the same form walk in step, and their rows are the same expressions. -/
theorem pieces : Pieces := ⟨rootStep, childStep, zeroStep, ledgerStep, sourceStep, rimStep, consumerStep⟩

/-- **Equal local types.** -/
theorem Gap5_of (hi : CriticalFK.I01.FieldInputMeasurable) (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (hE : CriticalFK.I01.PrimaryExtractionExists)
    (hM : CriticalFK.I01.MosaicLimitsExist) : CriticalFK.P1995.Gap5 := gap5_of_pieces hi hT hF hE hM pieces

end CriticalFK.P2070
#print axioms CriticalFK.P2070.Gap5_of
