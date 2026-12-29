import CriticalFK.P480Run

/-! P656: a tape realizing a prescribed split and sequence of directions. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P656
open S08 S48 F14

theorem split_realization (b : SideLengths) : ∃ u : unitInterval, splitOf b.perimeter u=b := by
  let v : ℝ := (b.left : ℝ) / ((b.left+b.right+1 : ℕ) : ℝ)
  have hd : (0 : ℝ) < ((b.left+b.right+1 : ℕ) : ℝ) := by positivity
  have hv0 : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) hd.le
  have hv1 : v ≤ 1 := (div_le_one hd).mpr (by exact_mod_cast (show b.left ≤ b.left+b.right+1 by omega))
  let u : unitInterval := ⟨v,hv0,hv1⟩
  have hk1 : b.perimeter-1=b.left+b.right+1 := by simp [SideLengths.perimeter]
  have hk2 : b.perimeter-2=b.left+b.right := by simp [SideLengths.perimeter]
  have hv : (u : ℝ) * ((b.perimeter-1 : ℕ) : ℝ) = b.left := by
    change v * ((b.perimeter-1 : ℕ) : ℝ) = _
    rw [hk1]
    exact div_mul_cancel₀ _ (ne_of_gt hd)
  refine ⟨u,?_⟩
  simp [splitOf,hv,hk2]

def prescribedTape (u : unitInterval) (κ : ℕ → Side) : Tape :=
  fun _ n => if n=0 then u else if κ (n-1)=.left then 0 else 1

theorem prescribedTape_start (u : unitInterval) (κ : ℕ → Side) : prescribedTape u κ [] 0=u := by
  simp [prescribedTape]

theorem prescribedTape_coins (u : unitInterval) (κ : ℕ → Side) : P480.coins (prescribedTape u κ)=κ := by
  funext i
  simp only [P480.coins,prescribedTape,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    ↓reduceIte,Nat.add_sub_cancel]
  cases κ i <;> norm_num [P480.coin]

theorem tape_realization (b : SideLengths) (κ : ℕ → Side) :
    ∃ τ : Tape, splitOf b.perimeter (τ [] 0)=b ∧ P480.coins τ=κ := by
  obtain ⟨u,hu⟩ := split_realization b
  exact ⟨prescribedTape u κ,by rwa [prescribedTape_start],prescribedTape_coins u κ⟩

end CriticalFK.P656
