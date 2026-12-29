import CriticalFK.P73ReturnRetraction

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

def firstKept (f : Perm α) (T : Set α) (d : T) (x : α) : T :=
  if h : ∃ k : ℕ, f^[k] x ∈ T then
    ⟨f^[Nat.find h] x, Nat.find_spec h⟩ else d

theorem firstKept_mem (f : Perm α) (T : Set α) (d : T) (x : T) :
    firstKept f T d x.val = x := by
  have h : ∃ k : ℕ, f^[k] x.val ∈ T := ⟨0, x.property⟩
  apply Subtype.ext
  simp only [firstKept, dite_eq_left h]
  rw [(Nat.find_eq_zero h).mpr x.property]
  rfl

theorem firstKept_skip (f : Perm α) (T : Set α) (d : T) (x : α) (hx : x ∉ T) :
    firstKept f T d (f x) = firstKept f T d x := by
  by_cases h : ∃ k : ℕ, f^[k] x ∈ T
  · have h' : ∃ k : ℕ, f^[k] (f x) ∈ T := by
      obtain ⟨k, hk⟩ := h
      cases k with
      | zero => exact (hx hk).elim
      | succ k => exact ⟨k, hk⟩
    apply Subtype.ext
    simp only [firstKept, dite_eq_left h, dite_eq_left h']
    rw [Nat.find_comp_succ h h' hx]
    rfl
  · have h' : ¬ ∃ k : ℕ, f^[k] (f x) ∈ T := by
      rintro ⟨k, hk⟩
      exact h ⟨k+1, hk⟩
    simp only [firstKept, dite_eq_right h, dite_eq_right h']

theorem firstKept_iterate (f : Perm α) (T : Set α) (d : T) (x : α) (k : ℕ)
    (hk : 0 < k) (hmin : ∀ i, 0 < i → i < k → f^[i] x ∉ T) :
    firstKept f T d (f^[k] x) = firstKept f T d (f x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k = 0
    · subst k; rfl
    · rw [Function.iterate_succ_apply', firstKept_skip _ _ _ _ (hmin _ (by omega) (by omega))]
      exact ih (by omega) (fun i hi hil => hmin i hi (by omega))

theorem firstKept_first (f : Perm α) (T : Set α) (d x : T) :
    firstKept f T d (f x.val) = returnPerm f T x := by
  have hh := firstKept_iterate f T d x.val (returnTime f T x) (returnTime_pos f T x)
    (fun i hi hlt => returnTime_min f T x hi hlt)
  change firstKept f T d (returnPerm f T x).val = _ at hh
  rw [firstKept_mem] at hh
  exact hh.symm

def nestedSubsetEquiv (S T : Set α) (h : T ⊆ S) : {x : S // x.val ∈ T} ≃ T where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, h x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem returnPerm_nested (f : Perm α) (S T : Set α) (h : T ⊆ S) :
    Function.Semiconj (nestedSubsetEquiv S T h)
      (returnPerm (returnPerm f S) {x : S | x.val ∈ T}) (returnPerm f T) := by
  by_cases ht : Nonempty T
  · let d : T := Classical.choice ht
    let e := nestedSubsetEquiv S T h
    let g : Perm {x : S // x.val ∈ T} := (e.trans (returnPerm f T)).trans e.symm
    let q : S → {x : S // x.val ∈ T} := fun x => e.symm (firstKept f T d x.val)
    have hs : ∀ x : S, firstKept f T d (returnPerm f S x).val = firstKept f T d (f x.val) := by
      intro x
      exact firstKept_iterate f T d x.val _ (returnTime_pos f S x)
        (fun i hi hlt hm => returnTime_min f S x hi hlt (h hm))
    have hr := returnPerm_retraction (returnPerm f S) {x : S | x.val ∈ T} g q (by
      intro x
      change e.symm (firstKept f T d (e x).val) = x
      rw [firstKept_mem, e.symm_apply_apply]) (by
      intro x
      change e.symm (firstKept f T d (returnPerm f S x.val).val) = _
      rw [hs]
      change e.symm (firstKept f T d (f (e x).val)) = e.symm (returnPerm f T (e x))
      rw [firstKept_first]) (by
      intro x hx
      change e.symm (firstKept f T d (returnPerm f S x).val) = e.symm (firstKept f T d x.val)
      rw [hs, firstKept_skip f T d x.val hx])
    intro x
    rw [hr]
    exact e.apply_symm_apply _
  · intro x
    exact (ht ⟨nestedSubsetEquiv S T h x⟩).elim

#print axioms returnPerm_nested
end CriticalFK.P73
