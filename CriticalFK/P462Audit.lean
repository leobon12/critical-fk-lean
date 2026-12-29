import CriticalFK.P462Unique
import CriticalFK.P462Measurable
import CriticalFK.S44Glue

/-! P462: exact types and axioms of the final theorems; `CritMap_exists` from the tasks A and B. -/
example : CriticalFK.S44.Q13_trunk → CriticalFK.S44.Q13_loops → CriticalFK.S44.Q13_slow → CriticalFK.S44.Q13_tour :=
  CriticalFK.P462.Q13_tour_of
example : CriticalFK.S44.Q13_trunk → CriticalFK.S44.Q13_loops → CriticalFK.S44.Q13_slow → CriticalFK.S44.TourUnique :=
  CriticalFK.P462.TourUnique_of
example : CriticalFK.S44.Q13_trunk → CriticalFK.S44.Q13_loops → CriticalFK.S44.Q13_meet → CriticalFK.S44.Q13_slow →
    CriticalFK.S44.Q13_driver → CriticalFK.S44.Q13_measurable := CriticalFK.P462.Q13_measurable_of

theorem CriticalFK.P462.CritMap_exists_of (h1 : CriticalFK.S44.Q13_trunk) (h2 : CriticalFK.S44.Q13_loops)
    (h3 : CriticalFK.S44.Q13_meet) (h4 : CriticalFK.S44.Q13_slow) (h5 : CriticalFK.S44.Q13_driver) :
    CriticalFK.S44.CritMap_exists :=
  CriticalFK.S44.critMap_of (CriticalFK.P462.Q13_tour_of h1 h2 h4) (CriticalFK.P462.Q13_measurable_of h1 h2 h3 h4 h5)

#print axioms CriticalFK.P462.Q13_tour_of
#print axioms CriticalFK.P462.TourUnique_of
#print axioms CriticalFK.P462.Q13_measurable_of
#print axioms CriticalFK.P462.CritMap_exists_of
