import CriticalFK.P2283
import CriticalFK.H27Closed
import CriticalFK.P801Whole
import CriticalFK.P793
import CriticalFK.P601
import CriticalFK.P621Final
import CriticalFK.P723Exact
import CriticalFK.P619AreaUp
import CriticalFK.P941Null

/-! P2283: `S49.E5_pair` with no hypothesis: K22's assembly with the scaling identity and the proved inputs put in. -/
namespace CriticalFK.P2283

theorem area_input : CriticalFK.S49.E3_area :=
  P793.E3_area_of (P801.WholePlane_of H27.u61a H27.u61as) (P801.WholePlaneLocalCoupling_of H27.u61a H27.u61as) P619.L25 P941.nullSets

theorem E5_pair_of : CriticalFK.S49.E5_pair :=
  K22.E5_pair_of P621.E5_disk_of area_input P601.E1_marks_of P723.nestedDisk PairScaling_of

#print axioms E5_pair_of
end CriticalFK.P2283
