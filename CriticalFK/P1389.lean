import CriticalFK.P575Plan
import CriticalFK.P576Station
import CriticalFK.P574Facts

/-! Gap 1 of the plan P575: every joint limit of the passage readings is invariant under
the shift of the scale. The telescoping argument is `P576.shift_invariant`; the facts on
the biased lift which it needs hold without hypotheses (`P574.liftFacts`). -/
namespace CriticalFK.P1389

theorem Gap1_of : CriticalFK.P575.Gap1 :=
  fun c buffers s interval _ hs hf _ _ hν =>
    P576.shift_invariant hs (P574.liftFacts c buffers s interval hs hf) hν

end CriticalFK.P1389
