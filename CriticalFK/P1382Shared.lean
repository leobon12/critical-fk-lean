import CriticalFK.P1382Plan
import CriticalFK.P548Plan

/-! `P1382.Gap1` follows from two pieces of the plan of P548. -/
theorem CriticalFK.P1382.Gap1_of_shared (h1 : CriticalFK.P548.Gap1) (h2 : CriticalFK.P548.Gap2) :
    CriticalFK.P1382.Gap1 := CriticalFK.P548.surfacesSettle_of h1 h2
