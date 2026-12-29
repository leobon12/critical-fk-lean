import CriticalFK.P1384Plan
import CriticalFK.P548Plan

/-! Pieces of the plan of P1384 which are pieces of other plans. -/
namespace CriticalFK.P1384

theorem Gap2_of_shared (h : CriticalFK.P548.Gap1) : CriticalFK.P1384.Gap2 := h
theorem Gap3_of_shared (h : CriticalFK.P548.Gap2) : CriticalFK.P1384.Gap3 := h

end CriticalFK.P1384
