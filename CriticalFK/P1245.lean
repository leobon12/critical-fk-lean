import CriticalFK.P1225Plan
import CriticalFK.P1205Final
import CriticalFK.P1206
import CriticalFK.P1207Gap3
import CriticalFK.P1208HandIn
import CriticalFK.P1209Final

/-! `P1225.Gap1`: the meeting picture controls the actual product. All five parts of P1065 are proved. -/
namespace CriticalFK.P1245

theorem Gap1_of : CriticalFK.P1225.Gap1 :=
  P1225.Gap1_of_P1065 P1205.Gap1_of P1206.Gap2_of P1207.Gap3_of P1208.Gap4_of P1209.Gap5_of

#print axioms Gap1_of

end CriticalFK.P1245
