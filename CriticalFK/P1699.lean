import CriticalFK.P1699Glued
import CriticalFK.P1699Law
import CriticalFK.P1637Plan
import CriticalFK.P1816Mixed

/-! P1699: `P1637.Gap2`, the conformal embedding of the glued pair of fans as a kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08 S48 P495 I01 P1637

/-- **`P1637.Gap2`**, from the scaled cut identity, the agreement of the lengths, and the law of the loops. -/
theorem Gap2_of (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) : CriticalFK.P1637.Gap2 := by
  exact fun Ω Z _ _ _ _ T Φ h h0 => P1816.embedding_mixed h9 hL hC Ω Z T Φ h h0

end CriticalFK.P1699
#print axioms CriticalFK.P1699.Gap2_of
