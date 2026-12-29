import CriticalFK.P1663Plan
import CriticalFK.P1589Gap
import CriticalFK.P1726
import CriticalFK.P1727

/-! The plan P1663 with all its pieces put in. -/

theorem CriticalFK.P1663.Gap3_of : CriticalFK.P967.Gap3 :=
  CriticalFK.P1663.Gap3_plan CriticalFK.P1589.Gap1_of CriticalFK.P1726.Gap2_of CriticalFK.P1727.Gap3_of

#print axioms CriticalFK.P1663.Gap3_of
