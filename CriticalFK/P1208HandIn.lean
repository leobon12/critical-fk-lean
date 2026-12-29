import CriticalFK.P1208
import CriticalFK.P1065Plan
namespace CriticalFK.P1208
theorem Gap4_of : CriticalFK.P1065.Gap4 := fun _ _ d P H =>
  meeting d P ⟨H.isBase, H.lift, H.measurable_shifts, H.other⟩
end CriticalFK.P1208
