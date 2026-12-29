import CriticalFK.P507Plan
import CriticalFK.P1739Main
import CriticalFK.P1740

/-! U10.10, recurrence, p. 178: the plan P507 with its two pieces, which are proved (P1739, P1740). -/
theorem CriticalFK.P507.U10_10_recurrence_real_of (hc : CriticalFK.I01.U10_10_intersections_real) :
    CriticalFK.I01.U10_10_recurrence_real :=
  CriticalFK.P507.U10_10_recurrence_real_plan CriticalFK.P1739.RecurrenceGeneral_of CriticalFK.P1740.TipLinks_of hc
#print axioms CriticalFK.P507.U10_10_recurrence_real_of
