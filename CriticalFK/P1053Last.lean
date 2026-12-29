import CriticalFK.P1053Open
import CriticalFK.P1047
import CriticalFK.P1048

/-! The cut exists at the loops of every depth: the two pieces of P892 are proved now. -/

namespace CriticalFK.P1053

theorem Gap3_of (c1 : S41.C1) (c2 : S41.C2) (loops : S49.E2_loops) (reach : S49.E2_reach) (success : S49.E2_success)
    (marks : S49.E1_marks) (limit : S49.E1_loops) (polar : S49.E1_polar) (plane : S43.WholePlane) (mobius : S43.WholePlaneMobius) :
    CriticalFK.P615.Gap3 :=
  Gap3_from_open P1047.GapExposed_of P1048.GapMeasurable_of c1 c2 loops reach success marks limit polar plane mobius

end CriticalFK.P1053

#print axioms CriticalFK.P1053.Gap3_of
