import CriticalFK.P564Entries

/-! Checks of `labelSeed`: a label i/p of a disk with perimeter p, and the label 1 of a slot
outside of it, are read back at the slots i and p of the list with p + 1 slots. -/
noncomputable section
open Set
namespace CriticalFK.P564
open I01

/-- The seed made from slot number i gives slot number i. -/
theorem slot_of_middle {p i : ℕ} (hi : i ≤ p) :
    cyclicSlot (p+1) (((i : ℝ) + 1/2) / (p + 1)) = some ⟨i,Nat.lt_succ_of_le hi⟩ := by
  have hp : ((p : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ⌊((i : ℝ) + 1/2) / (p + 1) * ((p + 1 : ℕ) : ℝ)⌋₊ = i := by
    rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hp]
    refine (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
  unfold cyclicSlot
  rw [dite_eq_left (Nat.succ_pos p)]
  refine congrArg some (Fin.ext ?_)
  simp only [h1]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)

theorem floor_label {p i : ℕ} (hp : 0 < p) : ⌊(i : ℝ) / p * p⌋₊ = i := by
  have h : (p : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ h, Nat.floor_natCast]

/-- A slot inside. -/
theorem label_inside {p i : ℕ} (hi : i < p) :
    cyclicSlot (p+1) (labelSeed p (.inr ((i : ℝ) / p))) = some ⟨i,Nat.lt_succ_of_lt hi⟩ := by
  simp only [labelSeed, floor_label (Nat.zero_lt_of_lt hi), min_eq_left hi.le]
  exact slot_of_middle hi.le

/-- A slot outside has the label p/p, and goes to the additional slot. -/
theorem label_outside {p : ℕ} (hp : 0 < p) :
    cyclicSlot (p+1) (labelSeed p (.inr ((p : ℝ) / p))) = some ⟨p,Nat.lt_succ_self p⟩ := by
  simp only [labelSeed, floor_label hp, min_self]
  exact slot_of_middle le_rfl

#print axioms label_inside
#print axioms label_outside
end CriticalFK.P564
