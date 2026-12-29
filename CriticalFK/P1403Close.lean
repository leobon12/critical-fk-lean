import CriticalFK.P1403
import CriticalFK.P1593
import CriticalFK.P1302Final

/-! `P1299.Gap2`: the six pieces of `P1302Plan` put into `P1403.Gap2_of_gaps`. -/
namespace CriticalFK.P1403

theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h2 : CriticalFK.S48.FanTheorem) : CriticalFK.P1299.Gap2 :=
  Gap2_of_gaps (P1593.Gap1_of h1 h2) P1594.Gap2_of P1595.Gap3_of P1596.Gap4_of P1597.Gap5_of P1598.Gap6_of

end CriticalFK.P1403
#print axioms CriticalFK.P1403.Gap2_of
