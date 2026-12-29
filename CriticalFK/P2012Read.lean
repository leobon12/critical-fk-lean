import CriticalFK.P2012Plan
import CriticalFK.P1492Nums
import CriticalFK.P1930Reads

/-! P2012: the numbers of one tested sample: cuts, small oscillation, dips (`Rec`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2012
open I01 P579

/-- A trace with a step has a target strictly inside. -/
theorem one_of {y : TargetedSample} (h : y.trace.steps ≠ []) : 1 < y.trace.perimeter := by
  change 1 < y.main.1
  unfold TargetedSample.trace targetedTrace at h
  dsimp only at h
  unfold targetedSteps at h
  split_ifs at h with h1
  · obtain ⟨⟨g, C, E⟩, h2⟩ := h1
    unfold TargetSplit at h2
    cases g with
    | bridge a j =>
      cases a with
      | left => obtain ⟨-, -, -, h3, h4⟩ := h2; omega
      | right => obtain ⟨-, h5, -, -, -, h3, h4⟩ := h2; dsimp only at h5 h3 h4; omega
    | face a runs => obtain ⟨-, h3, h4, -⟩ := h2; omega
  · exact absurd rfl h

/-- The numbers of a tested sample without the disk in use. -/
structure Rec (e : PassageCase) (r P : ℝ) (y : TargetedSample) : Prop where
  hr : 0 < r
  hP : 0 < P
  cut : outerCut e r false < y.base ∧ y.base + outerCut e r true < y.trace.steps.length
  io₁ : innerCut e r ≤ outerCut e r false
  io₂ : innerCut e r ≤ outerCut e r true
  osc : ∀ u : ℕ, y.base - innerCut e r ≤ u → u ≤ y.base + innerCut e r → ∀ a,
    |((y.trace.path u a - y.trace.path y.base a : ℤ) : ℝ)| ≤ (e.regime.v : ℝ) * P
  past : ∀ a, half e ≠ some (sideOf a, false) → ∃ u : ℕ, y.base - outerCut e r false ≤ u ∧ u ≤ y.base - innerCut e r ∧
    ((y.trace.path u a - y.trace.path y.base a : ℤ) : ℝ) ≤ -(10 * (e.regime.D : ℝ) * P)
  future : ∀ a, half e ≠ some (sideOf a, true) → ∃ u : ℕ, y.base + innerCut e r ≤ u ∧ u ≤ y.base + outerCut e r true ∧
    ((y.trace.path u a - y.trace.path y.base a : ℤ) : ℝ) ≤ -(10 * (e.regime.D : ℝ) * P)
  wall : e.kind = .initialWall → ∀ u ≤ y.base - outerCut e r false,
    10 * (e.regime.D : ℝ)*P < ((y.trace.height u - y.trace.label y.base e.half.coordinate : ℤ) : ℝ) ∧
    10 * (e.regime.D : ℝ)*P < ((y.trace.label y.base e.half.coordinate - y.trace.floor u : ℤ) : ℝ)

theorem half_ne {e : PassageCase} {a : Fin 2} {b : Bool} (h : half e ≠ some (sideOf a, b)) : e.kind = .none ∨ (⟨a, b⟩ : S21.Bit) ≠ e.half := by
  by_cases h0 : e.kind = .none
  · exact .inl h0
  · refine .inr fun h1 => h ?_
    unfold half
    rw [ite_eq_right h0, ← h1]

theorem rec_of {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} {y : TargetedSample} (h : Tested e r P y) : Rec e r P y := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hr, hP, R⟩ := P1492.room_of he h1
  obtain ⟨c1, c2⟩ := R.cut
  change outerCut e r false < y.base at c1
  change y.base + outerCut e r true < y.trace.steps.length at c2
  obtain ⟨-, q1, -⟩ := id he.1
  obtain ⟨q2, q3⟩ := lt_min_iff.1 q1
  have key : ∀ {a b : ℚ}, a < b → ⌊(a : ℝ)*r⌋₊ ≤ ⌊(b : ℝ)*r⌋₊ := fun h =>
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right (by exact_mod_cast h.le) hr.le)
  have io₁ : innerCut e r ≤ outerCut e r false := key q2
  have io₂ : innerCut e r ≤ outerCut e r true := key q3
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := h2
  refine ⟨hr, hP, ⟨c1, c2⟩, io₁, io₂, fun u u1 u2 a => ?_, fun a ha => ?_, fun a ha => ?_, R.wall⟩
  · have := R.osc ((u:ℤ) - y.base) a (by rw [abs_le]; omega)
    rw [show ((targetedView e r y).base : ℤ) = y.base from rfl, add_sub_cancel] at this
    exact this.le
  · obtain ⟨k, hk, h3⟩ := h9 ⟨a, false⟩ (half_ne ha)
    unfold cutLength at hk
    change k ≤ outerCut e r false - innerCut e r at hk
    simp only [cutValue, passageRecord, Bool.false_eq_true, ite_false, ite_true] at h3
    rw [P580.movesSum_last _ hk _ a (by change y.base - _ + _ ≤ y.trace.steps.length; omega)] at h3
    change ((y.trace.path ((y.base : ℤ) + -(innerCut e r : ℤ)) a - y.trace.path y.base a - (y.trace.path _ a - y.trace.path _ a) : ℤ) : ℝ) < _ at h3
    simp only [show (targetedView e r y).base = y.base from rfl] at h3
    refine ⟨y.base - innerCut e r - k, by omega, by omega, ?_⟩
    rw [show ((y.base - outerCut e r false + (outerCut e r false - innerCut e r) : ℕ) : ℤ) = (y.base : ℤ) + -(innerCut e r : ℤ) by omega,
      show y.base - outerCut e r false + (outerCut e r false - innerCut e r) - k = y.base - innerCut e r - k by omega] at h3
    push_cast at h3 ⊢; linarith
  · obtain ⟨k, hk, h3⟩ := h9 ⟨a, true⟩ (half_ne ha)
    unfold cutLength at hk
    change k ≤ outerCut e r true - innerCut e r at hk
    simp only [cutValue, passageRecord, one_ne_zero, ite_false, ite_true] at h3
    rw [P580.movesSum_take _ hk _ a] at h3
    change ((y.trace.path ((y.base : ℤ) + (innerCut e r : ℤ)) a - y.trace.path y.base a + (y.trace.path _ a - y.trace.path _ a) : ℤ) : ℝ) < _ at h3
    simp only [show (targetedView e r y).base = y.base from rfl] at h3
    refine ⟨y.base + innerCut e r + k, by omega, by omega, ?_⟩
    push_cast at h3 ⊢; linarith

end CriticalFK.P2012
