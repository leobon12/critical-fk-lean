import CriticalFK.K22Theorem12
import CriticalFK.K22Corollary13

/-! The main results of "The critical Liouville quantum sphere and geometric limits of FK maps at q = 4": Theorem 1.2 and Corollary 1.3, proved without hypotheses.
The statements `ST4.T1_2` and `ST4.C1_3` are in `ST4Convergence.lean` and `ST4GHP.lean`. -/
namespace CriticalFK

/-- **Theorem 1.2.** -/
theorem theorem_1_2 : ST4.T1_2 := K22.T1_2_of

/-- **Corollary 1.3.** -/
theorem corollary_1_3 : ST4.C1_3 := K22.C1_3_of

end CriticalFK

#print axioms CriticalFK.theorem_1_2
#print axioms CriticalFK.corollary_1_3
