import CriticalFK.P1232Use
import CriticalFK.P1226
import CriticalFK.P1227
import CriticalFK.P1228
import CriticalFK.P1229
import CriticalFK.P1230
import CriticalFK.P1233Main

/-! P1232: `P658.Gap3`, the statement for which `P909.Gap7` was planned, without hypotheses. The false text of `P909.Linked` is not used. -/

namespace CriticalFK.P1232

theorem P658_Gap3_of : CriticalFK.P658.Gap3 :=
  raw_of_gaps P1226.Gap1_of P1227.Gap2_of P1228.Gap3_of P1229.Gap4_of P1230.Gap5_of P1233.Gap8_of

end CriticalFK.P1232
#print axioms CriticalFK.P1232.P658_Gap3_of
