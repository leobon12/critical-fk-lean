import CriticalFK.P412Scales

/-! P412, supplement for the users of L11.2: the code of a set of leaves has
exactly the occupied boxes of the leaves, so its total is the `S` of E11.3. -/
noncomputable section
open scoped BigOperators Classical
open CriticalFK.S21
namespace CriticalFK.P412

/-- Nesting over several levels. -/
theorem gridBox_nest_pow (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) (U t : ℝ) {j d : ℕ}
    (h : j ≤ d) :
    gridBox (s.r j) U t = gridBox (s.r d) U t / ((s.R ^ (d - j) : ℕ) : ℤ) := by
  have hR0 : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [gridBox, gridBox, ← Int.floor_div_natCast, Nat.add_sub_cancel_left]
  congr 1
  simp only [Scales.r, pow_add, Nat.cast_pow]
  field_simp

/-- A code of the leaves occupies as many boxes as the leaves, at each level. -/
theorem boxes_card_of_encodes (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) {n A B : ℕ}
    {F : Leaves n} {U : ℝ} {c : AddressCode s.R s.J n A B} (hc : Encodes c F s U) (j : ℕ) :
    (c.boxes F.depth j).card = F.m s U j := by
  have key : ∀ e ∈ F.active j, ((c.box F.depth e j : ℕ) : ℤ) =
      gridBox (s.r j) U (F.time e) - gridBox s.T U 0 * (s.R : ℤ) ^ j := fun e he => by
    have hj : j ≤ F.depth e := (Finset.mem_filter.1 he).2
    have hp : (((s.R ^ (F.depth e - j) : ℕ)) : ℤ) ≠ 0 := by
      exact_mod_cast (pow_pos (by omega : 0 < s.R) _).ne'
    rw [AddressCode.box, Int.natCast_div, hc.2.2.2 e, gridBox_nest_pow s hT hR U _ hj]
    have e1 : (s.R : ℤ) ^ F.depth e = (s.R : ℤ) ^ j * ((s.R ^ (F.depth e - j) : ℕ) : ℤ) := by
      rw [Nat.cast_pow, ← pow_add]; congr 1; omega
    rw [e1, ← mul_assoc, Int.sub_mul_ediv_right _ _ hp]
  have hi : Function.Injective fun x : ℤ => x - gridBox s.T U 0 * (s.R : ℤ) ^ j :=
    fun a b h => by simpa using h
  rw [Leaves.m, ← Finset.card_image_of_injective _ hi,
    ← Finset.card_image_of_injective (c.boxes F.depth j) (Nat.cast_injective (R := ℤ)),
    Leaves.boxes, AddressCode.boxes, Finset.image_image, Finset.image_image]
  exact congrArg Finset.card (Finset.image_congr fun e he => key e he)

theorem total_of_encodes (s : Scales) (hT : 0 < s.T) (hR : 2 ≤ s.R) {n A B : ℕ}
    {F : Leaves n} {U : ℝ} {c : AddressCode s.R s.J n A B} (hc : Encodes c F s U) :
    c.total F.depth = F.total s U :=
  Finset.sum_congr rfl fun j _ => boxes_card_of_encodes s hT hR hc j

end CriticalFK.P412
