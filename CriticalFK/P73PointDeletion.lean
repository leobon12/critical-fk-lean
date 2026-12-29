import CriticalFK.P73PointRemoval
import CriticalFK.P73ReturnNesting

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

def deletePointEquiv (r : α) : {x : α // x ≠ r} ⊕ Unit ≃ α :=
  Equiv.ofBijective (Sum.elim Subtype.val (fun _ => r)) ⟨by
    rintro (x | u) (y | v) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (x.property he).elim
    · exact (y.property he.symm).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _), by
    intro x
    by_cases hx : x = r
    · exact ⟨.inr (), hx.symm⟩
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩⟩

def deletePointPred (f : Perm α) (r : α) (hr : f r ≠ r) : {x : α // x ≠ r} :=
  ⟨f.symm r, fun h => hr (by simpa only [apply_symm_apply] using (congrArg f h).symm)⟩

theorem deletePoint_reinsert (f : Perm α) (r : α) (hr : f r ≠ r) :
    Function.Semiconj (deletePointEquiv r)
      (pointInsert (returnPerm f {x | x ≠ r}) (deletePointPred f r hr)) f := by
  let a := deletePointPred f r hr
  have ha : f a.val = r := f.apply_symm_apply r
  have hret : (returnPerm f {x | x ≠ r} a).val = f r := by
    have hh : f^[2] a.val = f r := by change f (f a.val) = f r; rw [ha]
    rw [returnPerm_apply_of f {x | x ≠ r} a (k := 2) (by omega) (by rw [hh]; exact hr)
      (by
        intro i hi hil
        have he : i = 1 := by omega
        rw [he]
        change ¬ f a.val ≠ r
        exact not_not.mpr ha), hh]
  rintro (x | u)
  · by_cases hx : x = a
    · subst x
      rw [pointInsert_at]
      exact ha.symm
    · rw [pointInsert_other _ _ _ hx]
      change (returnPerm f {x | x ≠ r} x).val = f x.val
      apply returnPerm_apply_one
      intro he
      exact hx (Subtype.ext (f.injective (he.trans ha.symm)))
  · cases u
    rw [pointInsert_new]
    exact hret

theorem deletePoint_cycleCount (f : Perm α) (r : α) (hr : f r ≠ r) :
    cycleCount (returnPerm f {x | x ≠ r}) = cycleCount f := by
  rw [← cycleCount_pointInsert _ (deletePointPred f r hr)]
  exact cycleCount_equiv _ _ (deletePointEquiv r) (deletePoint_reinsert f r hr)

theorem deletePoint_mem_cycle (f : Perm α) (r : α) (hr : f r ≠ r) (x : α) :
    ∃ y : {x : α // x ≠ r}, f.SameCycle x y.val := by
  by_cases hx : x = r
  · subst x
    exact ⟨⟨f r, hr⟩, Perm.SameCycle.apply_right .rfl⟩
  · exact ⟨⟨x, hx⟩, .rfl⟩

#print axioms deletePoint_reinsert
#print axioms deletePoint_cycleCount
end CriticalFK.P73
