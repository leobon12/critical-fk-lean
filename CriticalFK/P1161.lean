import CriticalFK.P594Plan
import CriticalFK.P1161Bound
import CriticalFK.P1161Area

/-! P1161: `P594.Gap5`, the sizes of the map of random size. -/
namespace CriticalFK.P1161

theorem Gap5_of : CriticalFK.P594.Gap5 := ⟨size_probability, area_split⟩

end CriticalFK.P1161
