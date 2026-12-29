import CriticalFK.P1825Plan

/-! `P559.Gap5` through the new route of `P1825Plan` (no open piece). -/
namespace CriticalFK.P1293

theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P559.Gap5 := P1825.Gap5_plan h1 h3

end CriticalFK.P1293
#print axioms CriticalFK.P1293.Gap5_of
