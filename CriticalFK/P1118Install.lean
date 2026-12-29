import CriticalFK.P1118Repair
import CriticalFK.P1118

/-! P1118: `P562.Gap5` with the clause of `Separable` (a terminal belongs to one block). -/

theorem CriticalFK.P1118.Gap5_of : CriticalFK.P562.Gap5 :=
  CriticalFK.P1118.Gap5_of_once fun _ hc => hc.2.2.1.2
