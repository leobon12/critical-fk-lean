import CriticalFK.P1600
import CriticalFK.P1382Shared
import CriticalFK.P1513
import CriticalFK.P1514
import CriticalFK.P1650
import CriticalFK.P1651
import CriticalFK.P1652
import CriticalFK.P1653
import CriticalFK.P1654
import CriticalFK.P1655
import CriticalFK.P1656

/-! P1600: the final theorem. All pieces of `P1382Plan` are proved (P1513, P1514, P1650 to P1656). -/

/-- **`P557.Gap2`**: a family of extractions over one input can be recoupled so that all costs converge. -/
theorem CriticalFK.P1600.Gap2_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) : CriticalFK.P557.Gap2 :=
  Gap2_of_gaps (P1382.Gap1_of_shared (P1513.Gap1_of t f) (P1514.Gap2_of t f)) P1650.Gap2_of P1651.Gap3_of P1652.Gap4_of
    P1653.Gap5_of P1654.Gap6_of P1655.Gap7_of P1656.Gap8_of

#print axioms CriticalFK.P1600.Gap2_of
