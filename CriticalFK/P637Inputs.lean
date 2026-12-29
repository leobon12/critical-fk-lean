import CriticalFK.P290Final
import CriticalFK.P432R
import CriticalFK.P433Bound
import CriticalFK.P433Real
import CriticalFK.P435Main
import CriticalFK.P438Main

/-! P637: the proved reference-cut laws, including finite total seam length. -/

set_option autoImplicit false

namespace CriticalFK.P637

theorem second_cut : S41.C2 :=
  P435.C2_of_inputs (P432.Q7_R_of P290.Q6_law_of)
    P433.Q8_Z_of P433.Q8_bound_of

theorem reference_weldable (h6 : S41.Q6_match) : S41.U4_weldable :=
  P438.U4_weldable_of ⟨P290.Q6_law_of, h6⟩ second_cut

end CriticalFK.P637
