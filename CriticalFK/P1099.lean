import CriticalFK.P1099Assembly
import CriticalFK.P1099Geometry

/-! The canonical comparison layer with the complete union record. -/
namespace CriticalFK.P1099

/-- P1020's fourth gap, with no additional hypotheses. -/
theorem Gap4_of : CriticalFK.P1020.Gap4 :=
  Gap4_plan union_cells compact_component

#print axioms Gap4_of

end CriticalFK.P1099
