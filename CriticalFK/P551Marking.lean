import CriticalFK.P551Plan
import CriticalFK.P963

/-! One goal of the plan P551 needs only the piece `P551.Gap2`, which is proved. -/

theorem CriticalFK.P551.ChartMarkingFinite_of : CriticalFK.I01.ChartMarkingFinite :=
  CriticalFK.P551.ChartMarkingFinite_plan CriticalFK.P963.Gap2_of
#print axioms CriticalFK.P551.ChartMarkingFinite_of
