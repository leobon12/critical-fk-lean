import CriticalFK.P1140Plan
import CriticalFK.P1197

/-! P1200: exhaustion at the pole for the sphere law with the premises of `P1086.Inputs`
(`P1140.Gap2`). It is `P1064.Gap4`, proved in `P1197`. -/

theorem CriticalFK.P1200.Gap2_of : CriticalFK.P1140.Gap2 := fun p Q h =>
  CriticalFK.P1197.Gap4_of h.field_layers h.stabilization p Q h.geometry h.local_limit

#print axioms CriticalFK.P1200.Gap2_of
