import CriticalFK.P01A05Skel
import CriticalFK.P01Interfaces

/-! Critical-charge adaptation of SubcriticalLimit.A05Node; routing is valid for `d ≥ 2`. -/

set_option autoImplicit false

namespace CriticalFK.P01.A05

/-- **`StA05`**, two configurations meet. -/
theorem node (d : ℕ) [NeZero d] (hd : 2 ≤ d) : CriticalFK.P01.Skel.StA05 d := by
  intro K Ω _ P S D Λ A ω n n' z z' x j j' l hn hn' _ _ hj hj' hl hl'
  obtain ⟨w, hw, hwx⟩ := strong hd (Nat.le_succ_of_le hn) hn' hj hj' hl hl' x
  rw [max_eq_right hn] at hwx
  exact ⟨w, hw, fun i => (hwx i).trans (by linarith [Real.exp_pos (-(n' : ℝ))])⟩

end CriticalFK.P01.A05
