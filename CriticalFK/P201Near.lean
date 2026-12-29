import CriticalFK.P201Line
import IGBlueprint.S10Estimates
import IGBlueprint.Lib.N10_6Tilt

/-! P201: a line comes near to a fixed boundary point with a small probability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25

/-- The weights in the tree with the integer heights. -/
def Wt (l r : ℝ) : Prop := (l = -1 ∨ l = 0) ∧ (r = -1 ∨ r = 0)

/-- The exponent and the constant of the estimate. -/
structure Est (α C : ℝ) : Prop where
  pos : 0 < α
  le : α ≤ 1
  one : 1 ≤ C
  est : ∀ l r, Wt l r → ∀ X : ℝ, X ≠ 0 → ∀ h : ℝ, 0 < h →
    (ln l r).real (N10_6.nearPoint X (h * |X|)) ≤ C * h ^ α

theorem exists_est : ∃ α C, Est α C := by
  obtain ⟨a, C, ha, hC, hcap⟩ := n10_1 4 0 (-1) (-1) ord4 le_rfl (by norm_num)
  set C' := max 1 (max (C * 2 ^ a) (16 : ℝ)) with hC'
  have h16 : (16 : ℝ) ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  have h1C : 1 ≤ C' := le_max_left _ _
  have hCa : C * 2 ^ a ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨min a 1, C', lt_min ha one_pos, min_le_right _ _, h1C, fun l r hw X hX h hh => ?_⟩
  have hl : -2 < l := by rcases hw.1 with e | e <;> rw [e] <;> norm_num
  have hr : -2 < r := by rcases hw.2 with e | e <;> rw [e] <;> norm_num
  have hP := ln_prob hl hr
  have hmin : 0 < min a 1 := lt_min ha one_pos
  by_cases hs : h < 1 / 16
  · have hb : ∀ (s : Side) (z : ℝ), 0 ≤ z → -1 ≤ (Word.adjacent l r).cum s z ∧
        (Word.adjacent l r).cum s z ≤ 0 := fun s z hz => by
      rw [N3_2.cum_adjacent_side _ _ _ hz]
      rcases hw with ⟨e1 | e1, e2 | e2⟩ <;> cases s <;> simp [Side.select, e1, e2]
    have h1 := N10_6.near_any (by norm_num : (0 : ℝ) < 4) hcap (w := Word.adjacent l r)
      (N15_7Fin.ready_adj hl hr) hb hX hh hs
    refine h1.trans ?_
    rw [Real.mul_rpow (by norm_num) hh.le, ← mul_assoc]
    refine mul_le_mul hCa (Real.rpow_le_rpow_of_exponent_ge hh (by linarith) (min_le_left _ _))
      (by positivity) (by linarith)
  · refine measureReal_le_one.trans ?_
    have h2 : (1 / 16 : ℝ) ≤ h ^ (min a 1) := by
      by_cases h1 : h ≤ 1
      · calc (1 / 16 : ℝ) ≤ h := not_lt.1 hs
          _ = h ^ (1 : ℝ) := (Real.rpow_one h).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hh h1 (min_le_right _ _)
      · exact (by norm_num : (1 / 16 : ℝ) ≤ 1).trans (Real.one_le_rpow (not_le.1 h1).le hmin.le)
    nlinarith [mul_le_mul h16 h2 (by norm_num) (by linarith)]

end CriticalFK.P201
