import CriticalFK.S44StatementsNest

/-! Deterministic jump information carried by the nested lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469

lemma cellLens_sum (s : Side) (N : S42.Nest) (σ : List ℕ) :
    (S44.cellLens s N σ).1 + (S44.cellLens s N σ).2 =
      ((N σ).map fun p => p.2.1).getD 0 + (S42.outer (N.row σ)).toReal := by
  cases s <;> simp [S44.cellLens, Side.select, add_comm]

lemma cellLens_sum_pos {N : S42.Nest} (hF : S42.Fills N)
    (s : Side) {σ : List ℕ} {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    0 < (S44.cellLens s N σ).1 + (S44.cellLens s N σ).2 := by
  rw [cellLens_sum]
  simp only [hp, Option.map_some, Option.getD_some]
  exact add_pos_of_pos_of_nonneg (hF.pos σ p hp).1 ENNReal.toReal_nonneg

/-- The difference of the two trace values at a discovery is the signed
perimeter. This includes the switch from the parent parity in `Traces`
to the node parity in `foundAt`. -/
theorem traces_jump {N : S42.Nest} {x : ℝ → ℝ} (hT : S42.Traces N x)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    x (S44.foundAt N σ) - Function.leftLim x (S44.foundAt N σ) =
      if Even σ.length then
        (S44.cellLens s N σ).1 + (S44.cellLens s N σ).2
      else -((S44.cellLens s N σ).1 + (S44.cellLens s N σ).2) := by
  cases σ with
  | nil => exact (hσ rfl).elim
  | cons k τ =>
    rcases p with ⟨u, l, t⟩
    have ht := hT k τ u l t hp
    rw [cellLens_sum]
    simp only [hp, Option.map_some, Option.getD_some]
    by_cases hτ : Even τ.length
    · have hn : ¬ Even (k :: τ).length := by
        simpa only [List.length_cons, Nat.even_add_one, not_not] using hτ
      simp only [hτ, ↓reduceIte] at ht
      simp only [S44.foundAt, hn, ↓reduceIte, hp,
        Option.map_some, Option.getD_some]
      rw [ht.2.1, ht.2.2]
      ring
    · have hn : Even (k :: τ).length := by
        simpa only [List.length_cons, Nat.even_add_one] using hτ
      simp only [hτ, ↓reduceIte] at ht
      simp only [S44.foundAt, hn, ↓reduceIte]
      rw [ht.1, ht.2.1]
      ring

theorem traces_jump_abs {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hT : S42.Traces N x)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    |x (S44.foundAt N σ) - Function.leftLim x (S44.foundAt N σ)| =
      (S44.cellLens s N σ).1 + (S44.cellLens s N σ).2 := by
  rw [traces_jump hT s hσ hp]
  split
  · exact abs_of_pos (cellLens_sum_pos hF s hp)
  · rw [abs_neg, abs_of_pos (cellLens_sum_pos hF s hp)]

theorem traces_jump_pos_iff {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hT : S42.Traces N x)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    0 < x (S44.foundAt N σ) - Function.leftLim x (S44.foundAt N σ) ↔
      Even σ.length := by
  rw [traces_jump hT s hσ hp]
  have hp' := cellLens_sum_pos hF s hp
  split_ifs with he
  · exact iff_of_true hp' he
  · exact iff_of_false (by linarith) he

end CriticalFK.P469

#print axioms CriticalFK.P469.traces_jump
#print axioms CriticalFK.P469.traces_jump_abs
#print axioms CriticalFK.P469.traces_jump_pos_iff
