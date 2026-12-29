import CriticalFK.P997
import CriticalFK.P475Switch

/-! `P932.Gap2` with the length readout. -/
theorem CriticalFK.P997.Gap2_of : CriticalFK.P932.Gap2 :=
  CriticalFK.P997.Gap2_after CriticalFK.P475.lengthReadout_two_of
