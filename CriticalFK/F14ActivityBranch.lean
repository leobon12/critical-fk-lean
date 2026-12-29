import CriticalFK.F14Activity
import CriticalFK.P76BranchNorm

namespace CriticalFK.F14
open Set

/-- The subcritical spectral solution is the generating function of the original codes. -/
theorem activityReal_eq_branch {s : ℝ} (hs : s ∈ Ioo 0 1) :
    activityReal (8 / P76.branchQ s ^ 2) = P76.branchCoeff s := by
  have ht0 : 0 ≤ 8 / P76.branchQ s ^ 2 := by positivity
  have ht1 : 8 / P76.branchQ s ^ 2 < 1 := by
    rw [P76.branch_parameter hs]
    linarith [(P76.realDelta_mem_unit hs).1]
  exact P76.real_fixed_unique ht0 ht1 (activityReal_summable_norm ht1.le)
    (P76.branchCoeff_summable_norm hs) (activityReal_normMass_le ht1.le)
    (P76.branchNorm_lt_two hs).le (activityReal_zero _)
    (P76.branchCoeff_zero hs) (activityReal_fixed ht0 ht1.le)
    (P76.branchCoeff_fixed hs)

end CriticalFK.F14
