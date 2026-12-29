import CriticalFK.P1042
import CriticalFK.P475Switch

/-! `P983.Gap1` with the length readout. -/
theorem CriticalFK.P1042.Gap1_of : CriticalFK.P983.Gap1 :=
  CriticalFK.P1042.Gap1_after CriticalFK.P475.lengthReadout_two_of
