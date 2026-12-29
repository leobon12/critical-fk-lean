import CriticalFK.P503Boundary

noncomputable section
open scoped Classical
namespace CriticalFK.P503
open Equiv Function P73 S03 ST1

variable {α : Type} [Finite α]

theorem prepend_new (f : Perm α) (a : α) : pointPrepend f a (.inr ()) = .inl a := by
  rw [pointPrepend_eq,pointInsert_new,apply_symm_apply]

theorem prepend_old (f : Perm α) (a x : α) :
    pointPrepend f a (.inl x) = if f x = a then .inr () else .inl (f x) := by
  by_cases h : f x = a
  · rw [if_pos h,pointPrepend_eq,← h,symm_apply_apply,pointInsert_at]
  · rw [if_neg h,pointPrepend_eq,pointInsert_other]
    exact fun he => h ((f.apply_eq_iff_eq_symm_apply).mpr he)

theorem split_root (f : Perm α) (a : α) (k : ℕ) :
    splitFace f a k (.inl a) = .inl (f^[k] a) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  rw [splitFace,Perm.mul_apply,swap_apply_left,prepend_new]

theorem split_new (f : Perm α) (a : α) (k : ℕ) :
    splitFace f a k (.inr ()) =
      if f a = f^[k] a then .inr () else .inl (f a) := by
  letI : DecidableEq (α ⊕ Unit) := Classical.decEq _
  rw [splitFace,Perm.mul_apply,swap_apply_right,prepend_old]

theorem split_old (f : Perm α) (a x : α) (k : ℕ) (hx : x ≠ a) :
    splitFace f a k (.inl x) =
      if f x = f^[k] a then .inr () else .inl (f x) := by
  rw [splitFace,Perm.mul_apply]
  have hs : @swap (α ⊕ Unit) (Classical.decEq _) (.inl a) (.inr ()) (.inl x) = .inl x := by
    simp [swap_apply_def,hx]
  rw [hs,prepend_old]

theorem split_iter_new (f : Perm α) (a : α) (k n : ℕ)
    (hk : k ≤ minimalPeriod f a) (hn : n+1 < k) :
    (splitFace f a k)^[n+1] (.inr ()) = .inl (f^[n+1] a) := by
  have hne (j : ℕ) (hj : 0 < j) (hjk : j < k) : f^[j] a ≠ f^[k] a := by
    by_cases hkp : k = minimalPeriod f a
    · rw [hkp,iterate_minimalPeriod]
      exact iterate_ne_at_period f a (i := j) (j := 0) (by omega) (by omega) (by omega)
    · exact iterate_ne_at_period f a (by omega) (by omega) (by omega)
  induction n with
  | zero =>
    change splitFace f a k (.inr ()) = .inl (f a)
    rw [split_new]
    exact if_neg (show f a ≠ f^[k] a from hne 1 (by omega) hn)
  | succ n ih =>
    rw [iterate_succ_apply',ih (by omega),split_old]
    · rw [← iterate_succ_apply' (f : α → α) (n+1),if_neg (hne (n+2) (by omega) hn)]
    · exact iterate_ne_at_period f a (i := n+1) (j := 0) (by omega) (by omega) (by omega)

theorem chord_iter_new {q : ℕ} (E : Disk q) (k n : ℕ)
    (hk : k ≤ q+1) (hn : n+1 < k) :
    (chordFace E k)^[n+1] (.inr ()) = .inl ((capFace E)^[n+1] (.inr ())) := by
  rw [chordFace_eq]
  exact split_iter_new _ _ k n (by rw [← cycleSize_eq_period,capFace_root_size]; exact hk) hn

theorem capFace_full {q : ℕ} (E : Disk q) : (capFace E)^[q+1] (.inr ()) = .inr () := by
  have h := iterate_minimalPeriod (f := capFace E) (x := Sum.inr ())
  rw [← cycleSize_eq_period,capFace_root_size] at h
  exact h

end CriticalFK.P503
