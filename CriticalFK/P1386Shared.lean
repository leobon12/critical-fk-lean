import CriticalFK.P1386Plan
import CriticalFK.P548Plan

/-! Pieces of the plan of P1386 which are pieces of other plans. -/
namespace CriticalFK.P1386

theorem Gap1_of_shared (h : CriticalFK.P1384.Gap1) : CriticalFK.P1386.Gap1 := h
theorem Gap2_of_shared (h : CriticalFK.P548.Gap1) : CriticalFK.P1386.Gap2 := h
theorem Gap3_of_shared (h : CriticalFK.P548.Gap2) : CriticalFK.P1386.Gap3 := h

end CriticalFK.P1386
