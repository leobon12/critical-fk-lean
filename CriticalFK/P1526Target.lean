import CriticalFK.P1526Assembly
import CriticalFK.P1524
import CriticalFK.P1525
import CriticalFK.P967Disks

/-! P1526: `P559.Gap4`, the only statement for which `P1292.Gap3` is used, without hypotheses. The
dictionary enters in its oriented form `P1526.Gap3`; the unoriented text of `P1292.Gap3` is not used. -/
namespace CriticalFK.P1526

theorem Gap4_of : CriticalFK.P559.Gap4 :=
  Gap4_plan P1524.Gap1_of P1525.Gap2_of P967.readout_borel P967.cut_borel

#print axioms Gap4_of
end CriticalFK.P1526
