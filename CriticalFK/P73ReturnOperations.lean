import CriticalFK.P73ReturnPermutation

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α β : Type} [Finite α] [Finite β]

theorem returnTime_congr (f : Perm α) (g : Perm β) (e : α ≃ β)
    (he : Function.Semiconj e f g) (S : Set α) (T : Set β)
    (hS : ∀ a, a ∈ S ↔ e a ∈ T) (a : S) :
    returnTime f S a = returnTime g T (e.subtypeEquiv hS a) := by
  have hm : ∀ k, f^[k] a.val ∈ S ↔ g^[k] (e a.val) ∈ T := by
    intro k
    rw [hS, he.iterate_right k a.val]
  apply Nat.le_antisymm
  · exact returnTime_le f S a (returnTime_pos g T _)
      ((hm _).mpr (returnTime_mem g T _))
  · exact returnTime_le g T _ (returnTime_pos f S a)
      ((hm _).mp (returnTime_mem f S a))

theorem returnPerm_congr (f : Perm α) (g : Perm β) (e : α ≃ β)
    (he : Function.Semiconj e f g) (S : Set α) (T : Set β)
    (hS : ∀ a, a ∈ S ↔ e a ∈ T) :
    Function.Semiconj (e.subtypeEquiv hS) (returnPerm f S) (returnPerm g T) := by
  intro a
  apply Subtype.ext
  change e ((returnPerm f S a).val) = (returnPerm g T (e.subtypeEquiv hS a)).val
  rw [returnPerm_apply, returnPerm_apply, he.iterate_right,
    returnTime_congr f g e he S T hS a]
  rfl

theorem returnTime_min (f : Perm α) (S : Set α) (a : S) {i : ℕ}
    (hi : 0 < i) (hit : i < returnTime f S a) : f^[i] a.val ∉ S :=
  fun hm => (Nat.not_le_of_gt hit) (returnTime_le f S a hi hm)

theorem returnPerm_mul_left (f g : Perm α) (S : Set α)
    (hg : ∀ a, g a ∈ S ↔ a ∈ S) (hfix : ∀ a, a ∉ S → g a = a) :
    returnPerm (g * f) S = g.subtypePerm hg * returnPerm f S := by
  apply Equiv.ext
  intro a
  have hit : ∀ i, i < returnTime f S a → (g * f)^[i] a.val = f^[i] a.val := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), Perm.mul_apply]
      have hn := returnTime_min f S a (by omega : 0 < i + 1) hi
      rw [Function.iterate_succ_apply'] at hn
      rw [hfix _ hn]
      exact (Function.iterate_succ_apply' (f := (f : α → α)) i a.val).symm
  have ht : (g * f)^[returnTime f S a] a.val = g (f^[returnTime f S a] a.val) := by
    have hp := returnTime_pos f S a
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [hi, Function.iterate_succ_apply', hit i (by omega), Perm.mul_apply,
      Function.iterate_succ_apply']
  have hm : (g * f)^[returnTime f S a] a.val ∈ S := by
    rw [ht, hg]
    exact returnTime_mem f S a
  apply Subtype.ext
  rw [returnPerm_apply_of (g * f) S a (returnTime_pos f S a) hm (by
    intro i hi hit'
    rw [hit i hit']
    exact returnTime_min f S a hi hit'), ht]
  rfl

theorem iterate_inv_cancel (f : Perm α) (k : ℕ) (a : α) :
    (f⁻¹ : Perm α)^[k] (f^[k] a) = a := by
  change ((f⁻¹)^k) ((f^k) a) = a
  rw [inv_pow]
  exact (f^k).symm_apply_apply a

theorem returnPerm_inv (f : Perm α) (S : Set α) :
    returnPerm f⁻¹ S = (returnPerm f S)⁻¹ := by
  have hleft : Function.LeftInverse (returnPerm f⁻¹ S) (returnPerm f S) := by
    intro a
    let k := returnTime f S a
    have hk : 0 < k := returnTime_pos f S a
    have hm : (f⁻¹ : Perm α)^[k] (returnPerm f S a).val = a.val := by
      rw [returnPerm_apply]
      exact iterate_inv_cancel f k a.val
    have hmin : ∀ i : ℕ, 0 < i → i < k →
        (f⁻¹ : Perm α)^[i] (returnPerm f S a).val ∉ S := by
      intro i hi hik hmem
      have he : (f⁻¹ : Perm α)^[i] (returnPerm f S a).val = f^[k-i] a.val := by
        rw [returnPerm_apply]
        change (f⁻¹ : Perm α)^[i] (f^[k] a.val) = f^[k-i] a.val
        have he' : k = i + (k-i) := (Nat.add_sub_of_le (Nat.le_of_lt hik)).symm
        conv_lhs => rw [he', Function.iterate_add_apply]
        exact iterate_inv_cancel f i _
      rw [he] at hmem
      exact returnTime_min f S a (by omega) (by dsimp [k] at *; omega) hmem
    apply Subtype.ext
    rw [returnPerm_apply_of f⁻¹ S _ hk (hm ▸ a.property) hmin, hm]
  apply Equiv.ext
  intro b
  obtain ⟨a, rfl⟩ := (returnPerm f S).surjective b
  simpa using hleft a

#print axioms returnPerm_congr
#print axioms returnPerm_mul_left
#print axioms returnPerm_inv
end CriticalFK.P73
