import CriticalFK.P354Main
import CriticalFK.P35Class

/-! P354: the two statements of Section 8.8 on the slab laws, without hypotheses. -/
namespace CriticalFK.P354

/-- U8.9a, proved by P35. -/
theorem U8_9a_of : S16.U8_9a := P35.bridge_and_tail_class

end CriticalFK.P354

#print axioms CriticalFK.P354.U8_9a_of
#print axioms CriticalFK.P354.SlabGaussianFormula_of
