import CriticalFK.F02LogSquareTransfer
import CriticalFK.S03StatementsAnalytic

/-! The named Section 3 transfer obligation follows without any additional
named statement as hypothesis. -/

namespace CriticalFK.F02

theorem transfer_log_inverse_square_of : CriticalFK.S03.transfer_log_inverse_square := by
  intro H R theta q hR ht ht' hH hlim
  exact transfer_log_inverse_square hR ht ht' hH hlim

#print axioms transfer_log_inverse_square_of

end CriticalFK.F02
