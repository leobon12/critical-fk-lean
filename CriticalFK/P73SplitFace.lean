import CriticalFK.P73SplitPeriods

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv Function

variable {α : Type} [Finite α]

theorem pointPrepend_inv (f : Perm α) (a : α) :
    (pointPrepend f a)⁻¹ = pointInsert f⁻¹ a := by
  unfold pointPrepend pointInsert
  rw [mul_inv_rev, swap_inv]
  congr 1

/-- Insert an edge between two corners on one face. -/
def splitFace (f : Perm α) (a : α) (k : ℕ) : Perm (α ⊕ Unit) :=
  pointPrepend f (f^[k] a) * @Equiv.swap (α ⊕ Unit) (Classical.decEq _) (.inl a) (.inr ())

theorem splitFace_inv (f : Perm α) (a : α) (k : ℕ) :
    (splitFace f a k)⁻¹ =
      @Equiv.swap (α ⊕ Unit) (Classical.decEq _) (.inr ()) (.inl a) * pointInsert f⁻¹ (f^[k] a) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  rw [splitFace, mul_inv_rev, swap_inv, pointPrepend_inv]
  congr 1
  exact Equiv.swap_comm _ _

theorem splitFace_preperiod (f : Perm α) (a : α) (k : ℕ) :
    minimalPeriod (pointInsert f⁻¹ (f^[k] a)) (.inr ()) = minimalPeriod f a + 1 := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  rw [pointInsert_period_new, ← cycleSize_eq_period, cycleSize_inv,
    cycleSize_sameCycle f (a := f^[k] a) (b := a)
      ((permGraph_reachable_iff f _ _).mp (permGraph_iterate f a k)).symm,
    cycleSize_eq_period]

theorem splitFace_turn (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ minimalPeriod f a) :
    (pointInsert f⁻¹ (f^[k] a))^[k] (.inr ()) = .inl a := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  have hp : minimalPeriod (f⁻¹ : Perm α) (f^[k] a) = minimalPeriod f a := by
    have := splitFace_preperiod f a k
    rw [pointInsert_period_new] at this
    omega
  have ht := pointInsert_iter_new f⁻¹ (f^[k] a) (k - 1) (by rw [hp]; omega)
  rw [Nat.sub_add_cancel hk] at ht
  rw [ht]
  exact congrArg Sum.inl (f.left_inv.iterate k a)

theorem splitFace_periods (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ minimalPeriod f a) :
    minimalPeriod (splitFace f a k) (.inl a) = minimalPeriod f a + 1 - k ∧
      minimalPeriod (splitFace f a k) (.inr ()) = k := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  have hs := split_cycle_periods (pointInsert f⁻¹ (f^[k] a)) (.inr ()) (.inl a) k hk
    (by rw [splitFace_preperiod]; omega) (splitFace_turn f a k hk hle)
  rw [← splitFace_inv, splitFace_preperiod] at hs
  simp only [← cycleSize_eq_period, cycleSize_inv] at hs ⊢
  exact hs.symm

theorem splitFace_separate (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ minimalPeriod f a) :
    ¬ (splitFace f a k).SameCycle (.inl a) (.inr ()) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  have ht := splitFace_turn f a k hk hle
  have h := swap_splits_cycle (pointInsert f⁻¹ (f^[k] a))
    (show (.inr () : α ⊕ Unit) ≠ .inl a from Sum.inr_ne_inl)
    (ht ▸ (permGraph_reachable_iff _ _ _).mp
      (permGraph_iterate (pointInsert f⁻¹ (f^[k] a)) (.inr ()) k))
  rw [← splitFace_inv, Perm.sameCycle_inv, Perm.sameCycle_comm] at h
  exact h

theorem splitFace_count (f : Perm α) (a : α) (k : ℕ)
    (hk : 0 < k) (hle : k ≤ minimalPeriod f a) :
    cycleCount (splitFace f a k) = cycleCount f + 1 := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  have ht := splitFace_turn f a k hk hle
  have h := cycleCount_swap_split (pointInsert f⁻¹ (f^[k] a)) (.inr ()) (.inl a)
    Sum.inr_ne_inl
    (ht ▸ (permGraph_reachable_iff _ _ _).mp
      (permGraph_iterate (pointInsert f⁻¹ (f^[k] a)) (.inr ()) k))
  rwa [← splitFace_inv, cycleCount_inv, cycleCount_pointInsert, cycleCount_inv] at h

#print axioms splitFace_periods
#print axioms splitFace_count
end CriticalFK.P73
