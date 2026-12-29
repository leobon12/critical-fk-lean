import CriticalFK.P1000Borel
import CriticalFK.P1000Support

/-! A common Borel view agreeing with the raw root and cell views. -/
namespace CriticalFK.P1000

theorem Gap1_of : CriticalFK.P888.Gap1 := outline borelVersion goodSupport

end CriticalFK.P1000
#print axioms CriticalFK.P1000.Gap1_of
