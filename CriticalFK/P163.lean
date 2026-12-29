import CriticalFK.P163Complete
import CriticalFK.S08StatementsPeeling

/-! P163: the printed lemma is the three central clauses of L5.10f. -/
namespace CriticalFK.P163

theorem L5_10_of (h1 : CriticalFK.S08.L5_10f) : CriticalFK.S08.L5_10 :=
  ⟨h1.2.1, h1.2.2.1, h1.2.2.2.1⟩

#print axioms L5_10_of

end CriticalFK.P163
