import CriticalFK.P1093Encoding
import CriticalFK.P1093StoppedLaw

namespace CriticalFK.P1093

/-- The branch stopped after its first radius crossing has measurable
integer heights and fair finite increment cylinders. -/
theorem Gap2_of : CriticalFK.P1022.Gap2 :=
  Gap2_plan walkEncoding_of stoppedCylinders_of

#print axioms Gap2_of

end CriticalFK.P1093
