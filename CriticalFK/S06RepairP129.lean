import CriticalFK.S06StatementsEstimates

/-! The statement itself has been corrected in place (`S06StatementsEstimates.lean`).
The name here is kept for the proofs which import it: it is the corrected original. -/

namespace CriticalFK.S06

def U4_10_radial_repaired : Prop := U4_10_radial
theorem U4_10_radial_repaired_of (h : U4_10_radial) : U4_10_radial_repaired := h

end CriticalFK.S06
