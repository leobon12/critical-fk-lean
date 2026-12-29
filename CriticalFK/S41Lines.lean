import CriticalFK.S41StatementsWeld
import CriticalFK.S41StatementsSecond
import CriticalFK.S41LinesRev

/-! S41: the lines sampled from ∞ have the laws of the lines sampled from 0 (`IGBlueprint` 14.2, reversibility, `κ = 4` included).
So the four versions of (C2) are two, and the mirror image exchanges these two. -/

set_option autoImplicit false
noncomputable section
open IGBlueprint MoT

namespace CriticalFK.S41

/-- The law of a line does not depend on the end from which it is sampled. -/
theorem lineLaw_eq (back : Bool) (t : Side) : lineLaw back t = lineTouching t := by
  cases back
  · rfl
  · have h0 : (-2 : ℝ) < 0 := by norm_num
    have h1 : (-2 : ℝ) < -1 := by norm_num
    cases t
    · exact turn_adj h0 h1
    · exact turn_adj h1 h0

/-- The version `back = true` of (C2) is the version `back = false`. -/
theorem secondCut_back (back : Bool) (t : Side) (h : SecondCut false t) : SecondCut back t := by
  unfold SecondCut at h ⊢; rw [lineLaw_eq] at h ⊢; exact h

end CriticalFK.S41
