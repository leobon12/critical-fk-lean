import CriticalFK.P73ChordConnected

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

theorem swap_cycle_le (f : Perm α) (a b : α) (hab : f.SameCycle a b)
    {x y : α} (h : (swap a b * f).SameCycle x y) : f.SameCycle x y := by
  apply cycle_transfer (swap a b * f) f _ h
  intro z
  have hz : f.SameCycle z (f z) := Perm.SameCycle.apply_right .rfl
  by_cases ha : f z = a
  · simpa only [Perm.mul_apply, ha, swap_apply_left] using hz.trans (ha ▸ hab)
  by_cases hb : f z = b
  · simpa only [Perm.mul_apply, hb, swap_apply_right] using hz.trans (hb ▸ hab.symm)
  simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb] using hz

theorem swap_join_root (f : Perm α) (a b : α) (hab : ¬ f.SameCycle a b) (x : α) :
    (swap a b * f).SameCycle a x ↔ f.SameCycle a x ∨ f.SameCycle b x := by
  rw [← mergeClass_eq_iff f a b a x hab]
  have hn : cycleClass f a ≠ cycleClass f b := fun h => hab ((cycleClass_eq_iff _ _ _).mp h)
  unfold mergeClass
  rw [if_neg hn]
  by_cases hx : cycleClass f x = cycleClass f b
  · rw [if_pos hx]
    exact iff_of_true rfl (Or.inr ((cycleClass_eq_iff _ _ _).mp hx.symm))
  · rw [if_neg hx]
    rw [cycleClass_eq_iff]
    exact (or_iff_left (fun h => hx ((cycleClass_eq_iff _ _ _).mpr h.symm))).symm

theorem swap_join_other (f : Perm α) (a b : α) (hab : ¬ f.SameCycle a b)
    (x y : α) (ha : ¬ f.SameCycle a x) (hb : ¬ f.SameCycle b x) :
    (swap a b * f).SameCycle x y ↔ f.SameCycle x y := by
  rw [← mergeClass_eq_iff f a b x y hab]
  have hxa : cycleClass f x ≠ cycleClass f a := fun h => ha ((cycleClass_eq_iff _ _ _).mp h.symm)
  have hxb : cycleClass f x ≠ cycleClass f b := fun h => hb ((cycleClass_eq_iff _ _ _).mp h.symm)
  unfold mergeClass
  rw [if_neg hxb]
  by_cases hy : cycleClass f y = cycleClass f b
  · rw [if_pos hy]
    exact iff_of_false hxa (fun h => hxb (((cycleClass_eq_iff _ _ _).mpr h).trans hy))
  · rw [if_neg hy, cycleClass_eq_iff]

theorem splitFace_cycle_le (f : Perm α) (a : α) (k : ℕ) {x y : α ⊕ Unit}
    (h : (splitFace f a k).SameCycle x y) :
    f.SameCycle (pointRetr (f^[k] a) x) (pointRetr (f^[k] a) y) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  have hab : (pointInsert f⁻¹ (f^[k] a)).SameCycle (.inr ()) (.inl a) := by
    rw [pointInsert_sameCycle]
    exact Perm.sameCycle_inv.mpr
      ((permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)).symm
  have hi := Perm.sameCycle_inv.mpr h
  rw [splitFace_inv] at hi
  have ht := swap_cycle_le _ _ _ hab hi
  rw [pointInsert_sameCycle, Perm.sameCycle_inv] at ht
  exact ht

theorem splitFace_root_union (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ Function.minimalPeriod f a) (x : α ⊕ Unit) :
    f.SameCycle a (pointRetr (f^[k] a) x) ↔
      (splitFace f a k).SameCycle (.inr ()) x ∨
        (splitFace f a k).SameCycle (.inl a) x := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  let g := (splitFace f a k)⁻¹
  have hs : ¬ g.SameCycle (.inr ()) (.inl a) := by
    rw [Perm.sameCycle_inv, Perm.sameCycle_comm]
    exact splitFace_separate f a k hk hle
  have he : swap (.inr ()) (.inl a) * g = pointInsert f⁻¹ (f^[k] a) := by
    dsimp [g]
    rw [splitFace_inv, ← mul_assoc, swap_mul_self, one_mul]
  have h := swap_join_root g (.inr ()) (.inl a) hs x
  rw [he, pointInsert_sameCycle, Perm.sameCycle_inv] at h
  simp only [g, Perm.sameCycle_inv] at h
  have hab := (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)
  exact (show f.SameCycle a (pointRetr (f^[k] a) x) ↔
      f.SameCycle (f^[k] a) (pointRetr (f^[k] a) x) from
    ⟨fun h => hab.symm.trans h, fun h => hab.trans h⟩).trans h

theorem splitFace_other_cycle (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ Function.minimalPeriod f a) (x : α)
    (hx : ¬ f.SameCycle a x) (y : α ⊕ Unit) :
    (splitFace f a k).SameCycle (.inl x) y ↔
      f.SameCycle x (pointRetr (f^[k] a) y) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  let g := (splitFace f a k)⁻¹
  have hs : ¬ g.SameCycle (.inr ()) (.inl a) := by
    rw [Perm.sameCycle_inv, Perm.sameCycle_comm]
    exact splitFace_separate f a k hk hle
  have hn := (not_congr (splitFace_root_union f a k hk hle (.inl x))).mp hx
  simp only [not_or] at hn
  have he : swap (.inr ()) (.inl a) * g = pointInsert f⁻¹ (f^[k] a) := by
    dsimp [g]
    rw [splitFace_inv, ← mul_assoc, swap_mul_self, one_mul]
  have h := swap_join_other g (.inr ()) (.inl a) hs (.inl x) y
    (by simpa only [g, Perm.sameCycle_inv] using hn.1)
    (by simpa only [g, Perm.sameCycle_inv] using hn.2)
  rw [he, pointInsert_sameCycle, Perm.sameCycle_inv] at h
  simpa only [g, Perm.sameCycle_inv, pointRetr, Sum.elim_inl, id_eq] using h.symm

theorem splitFace_other_counts (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ Function.minimalPeriod f a) (x : α)
    (hx : ¬ f.SameCycle a x) (P : α → Prop) :
    cycleSize (splitFace f a k) (.inl x) = cycleSize f x ∧
      crossedCycleSize (splitFace f a k) (capPredicate P) (.inl x) = crossedCycleSize f P x := by
  have hab := (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)
  have hnew : ¬ (splitFace f a k).SameCycle (.inl x) (.inr ()) := by
    rw [splitFace_other_cycle f a k hk hle x hx]
    exact fun h => hx (hab.trans h.symm)
  constructor
  · unfold cycleSize
    rw [card_sum_subtype]
    have he := Nat.card_congr (Equiv.subtypeEquivRight (fun y =>
      splitFace_other_cycle f a k hk hle x hx (.inl y)))
    rw [he]
    haveI : IsEmpty {u : Unit // (splitFace f a k).SameCycle (.inl x) (.inr u)} :=
      ⟨fun ⟨u, hu⟩ => by cases u; exact hnew hu⟩
    rw [Nat.card_of_isEmpty (α := {u : Unit // (splitFace f a k).SameCycle (.inl x) (.inr u)}), Nat.add_zero]
    rfl
  · unfold crossedCycleSize
    rw [card_sum_subtype]
    change Nat.card {y // (splitFace f a k).SameCycle (.inl x) (.inl y) ∧ P y} +
      Nat.card {u : Unit // (splitFace f a k).SameCycle (.inl x) (.inr u) ∧ False} = _
    have he := Nat.card_congr (Equiv.subtypeEquivRight (fun y =>
      and_congr (splitFace_other_cycle f a k hk hle x hx (.inl y)) (Iff.rfl (a := P y))))
    rw [he]
    simp [pointRetr]

#print axioms splitFace_root_union
#print axioms splitFace_other_counts
end CriticalFK.P73
