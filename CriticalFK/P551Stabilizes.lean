import CriticalFK.P551Plan
import CriticalFK.P964
import CriticalFK.P965Final

/-! One goal of the plan P551 needs only the pieces 3 and 4, which are proved. -/
theorem CriticalFK.P551.ChartCodeStabilizes_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.I01.ChartCodeStabilizes :=
  CriticalFK.P551.ChartCodeStabilizes_plan (CriticalFK.P964.Gap3_of h1 h3) (CriticalFK.P965.Gap4_of h1 h3)
#print axioms CriticalFK.P551.ChartCodeStabilizes_of
