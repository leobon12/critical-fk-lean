import CriticalFK.P445
import CriticalFK.P188
import CriticalFK.P189Base
import CriticalFK.P85Concentration
import CriticalFK.F02SectionThreeLeading
import CriticalFK.F03S03Continuation
import CriticalFK.P72Core

/-! P494, the two inputs from Section 5 are theorems: all their steps in Section 3 are proved. -/
namespace CriticalFK.P494

theorem ring_generating : S03.E3_2 := P72.E3_2_of P70.U3_tutte_of P71.U3_disk_of P73.U3_gasketWeights_of
theorem disk_bounds : S03.U3_criticalDisk := P75.U3_criticalDisk_of P73.E3_3_of
theorem partition_growth : S03.E3_1a :=
  F02.E3_1a_of ring_generating (F03.E3_6_of (P77.E3_5_of (P77.U3_endpoint_of
    (P76.U3_hilbertSetup_of (P76.U3_resolvent_of disk_bounds P73.E3_3_of)) disk_bounds)))
    (P72.U3_core_of ring_generating) disk_bounds
theorem reservoir_limit : S09.ReservoirLocalLimit := P188.ReservoirLocalLimit_of P445.E3_8_proved
theorem base_sum : S09.U5_18a := P189.U5_18a_of disk_bounds (P85.U3_ringConcentration_of disk_bounds partition_growth) partition_growth

end CriticalFK.P494
