import CriticalFK.P480Attach

/-! P959: the side of a direction. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P959
open F14

/-- The side which the physical sign `b` gives to a face. -/
def sd (b : Bool) : Side := if b then .right else .left

theorem sd_injective : Function.Injective sd := by
  intro a b h
  cases a <;> cases b <;> simp_all [sd]

/-- The sign with the side of the uniform number `u`. -/
def bit (u : unitInterval) : Bool := !decide ((u : ℝ) < 1 / 2)

theorem sd_bit (u : unitInterval) : sd (bit u) = P480.coin u := by
  unfold bit P480.coin
  by_cases h : (u : ℝ) < 1 / 2
  · rw [decide_eq_true h,ite_eq_left h]; rfl
  · rw [decide_eq_false h,ite_eq_right h]; rfl

end CriticalFK.P959
