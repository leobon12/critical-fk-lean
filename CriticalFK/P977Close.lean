import CriticalFK.P977
import CriticalFK.P475Switch

/-! `P928.Gap3` with the chart definitions. -/
theorem CriticalFK.P977.Gap3_of (h1 : CriticalFK.S44.Q13_transport) : CriticalFK.P928.Gap3 :=
  CriticalFK.P977.Gap3_after CriticalFK.P475.outside_of h1
