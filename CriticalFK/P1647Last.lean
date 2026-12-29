import CriticalFK.P1647Final
import CriticalFK.P1681

/-- Transports which leave a sweep are read on the parts (`P965.Gap6`): the marks on ring cuts (`P1645.Gap8`) are
proved in `P1681`. -/
theorem CriticalFK.P1647.Gap6_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P965.Gap6 :=
  CriticalFK.P1647.Gap6_wait hT hF (CriticalFK.P1681.Gap8_of hT hF)

#print axioms CriticalFK.P1647.Gap6_of
