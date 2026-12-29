import CriticalFK.P73SplitFaceCycles

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

theorem positive_cycle_index (f : Perm α) (a b : α) (h : f.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Function.minimalPeriod f a ∧ f^[k] a = b := by
  obtain ⟨i, hi⟩ := (permOrbitEquiv f a).surjective ⟨b, h⟩
  have he : f^[i.val] a = b := congrArg Subtype.val hi
  by_cases hz : i.val = 0
  · have hab : a = b := by simpa only [hz, Function.iterate_zero, id_eq] using he
    exact ⟨_, Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a),
      le_rfl, (Function.iterate_minimalPeriod).trans hab⟩
  · exact ⟨i.val, Nat.pos_of_ne_zero hz, Nat.le_of_lt i.isLt, he⟩

/-- A split with two distinct resulting boundary cycles must have used two
corners of the same original boundary cycle. -/
theorem split_corner_sameCycle (f : Perm α) (a b : α)
    (h : ¬ (pointPrepend f b * @swap (α ⊕ Unit) (Classical.decEq _) (.inl a) (.inr ())).SameCycle
      (.inl a) (.inr ())) : f.SameCycle a b := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  by_contra hn
  have he : (pointPrepend f b * swap (.inl a) (.inr ()))⁻¹ =
      swap (.inr ()) (.inl a) * pointInsert f⁻¹ b := by
    rw [mul_inv_rev, swap_inv, pointPrepend_inv]
    congr 1
    exact swap_comm _ _
  have hsep : ¬ (pointInsert f⁻¹ b).SameCycle (.inr ()) (.inl a) := by
    rw [pointInsert_sameCycle, Perm.sameCycle_inv]
    exact fun hc => hn hc.symm
  have hj := (swap_join_root (pointInsert f⁻¹ b) (.inr ()) (.inl a) hsep (.inl a)).mpr
    (Or.inr Perm.SameCycle.rfl)
  rw [← he, Perm.sameCycle_inv] at hj
  exact h hj.symm

theorem split_recognition (f : Perm α) (a b : α)
    (h : ¬ (pointPrepend f b * @swap (α ⊕ Unit) (Classical.decEq _) (.inl a) (.inr ())).SameCycle
      (.inl a) (.inr ())) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Function.minimalPeriod f a ∧
      b = f^[k] a ∧
      pointPrepend f b * @swap (α ⊕ Unit) (Classical.decEq _) (.inl a) (.inr ()) = splitFace f a k := by
  obtain ⟨k, hk, hle, he⟩ := positive_cycle_index f a b (split_corner_sameCycle f a b h)
  exact ⟨k, hk, hle, he.symm, by rw [← he]; rfl⟩

#print axioms split_recognition
end CriticalFK.P73
