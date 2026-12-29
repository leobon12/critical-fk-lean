import CriticalFK.P1923Plan
import CriticalFK.P1956Mass

/-! P1956: `P1923.Gap2`: scales without a jump at a cutoff and without a large jump at the end of a sweep are an open set of full measure. -/
namespace CriticalFK.P1956

theorem Gap2_of : CriticalFK.P1923.Gap2 := Gap2_small small

end CriticalFK.P1956
#print axioms CriticalFK.P1956.Gap2_of
