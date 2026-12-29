import CriticalFK.P73ReturnOperations

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {Y : Type} [Finite Y]

/-- Deleting occurrences preserves the induced successor when the discarded
chains have a retraction constant along each chain. -/
theorem returnPerm_retraction (f : Perm Y) (S : Set Y) (g : Perm S) (q : Y → S)
    (hq : ∀ x : S, q x.val = x)
    (hfirst : ∀ x : S, q (f x.val) = g x)
    (hskip : ∀ x : Y, x ∉ S → q (f x) = q x) : returnPerm f S = g := by
  apply Equiv.ext
  intro x
  have hiter : ∀ k : ℕ, 0 < k → k ≤ returnTime f S x → q (f^[k] x.val) = g x := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk hle
      by_cases hz : k = 0
      · subst k
        exact hfirst x
      · rw [Function.iterate_succ_apply', hskip _ (returnTime_min f S x (by omega) (by omega))]
        exact ih (by omega) (by omega)
  have hh := hiter _ (returnTime_pos f S x) le_rfl
  change q (returnPerm f S x).val = g x at hh
  rwa [hq] at hh

end CriticalFK.P73
