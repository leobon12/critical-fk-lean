import CriticalFK.P542Budget
import CriticalFK.P542Gaps
import CriticalFK.P557Plan

/-! P542, plan: Corollary 8.4 for the raw maps and for the maps with exactly n edges, pp. 147--148.
Pieces: `P557.Gap1` (one coupling for each size), `P557.Gap2` (recoupling), `P542.Gap3`, `P542.Gap4`. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P542
open CriticalFK.I01

theorem U8_5_raw_on_plan (h1 : CriticalFK.P557.Gap1) (h2 : CriticalFK.P557.Gap2) (ha : CriticalFK.I01.U8_5_advance_actual)
    (he : CriticalFK.I01.E8_1) : CriticalFK.I01.U8_5_raw_on := U8_5_raw_on'_from h1 h2 ha he

theorem C8_4b_of (h : CriticalFK.I01.U8_5_raw_on) : CriticalFK.I01.C8_4b := C8_4b'_of h

theorem C8_4a_of (h : CriticalFK.I01.C8_4b) : CriticalFK.I01.C8_4a := C8_4a'_of h

theorem U8_5_volume_plan (h3 : CriticalFK.P542.Gap3) (h4 : CriticalFK.P542.Gap4) (h : CriticalFK.I01.U8_5_raw_on)
    (hP : CriticalFK.I01.SpatialProfilesMeasurable) : CriticalFK.I01.U8_5_volume := U8_5_volume'_from h3 h h4 hP

end CriticalFK.P542

#print axioms CriticalFK.P542.U8_5_raw_on_plan
#print axioms CriticalFK.P542.C8_4b_of
#print axioms CriticalFK.P542.C8_4a_of
#print axioms CriticalFK.P542.U8_5_volume_plan
