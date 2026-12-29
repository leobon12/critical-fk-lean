import CriticalFK.P73BridgeReconstruction

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {α β : Type}

def oldPointEquiv : α ≃ {x : α ⊕ Unit // x ≠ .inr ()} where
  toFun x := ⟨.inl x, Sum.inl_ne_inr⟩
  invFun x := match x with
    | ⟨.inl a, _⟩ => a
    | ⟨.inr u, h⟩ => False.elim (h (congrArg Sum.inr (Subsingleton.elim _ _)))
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨a | u, h⟩
    · rfl
    · exact (h (congrArg Sum.inr (Subsingleton.elim _ _))).elim

def removePoint (e : α ⊕ Unit ≃ β ⊕ Unit) (he : e (.inr ()) = .inr ()) : α ≃ β :=
  oldPointEquiv.trans ((Equiv.subtypeEquiv e (by
    intro x
    rw [← he, e.injective.ne_iff])).trans oldPointEquiv.symm)

theorem removePoint_apply (e : α ⊕ Unit ≃ β ⊕ Unit) (he : e (.inr ()) = .inr ()) (x : α) :
    e (.inl x) = .inl (removePoint e he x) := by
  have hn : e (.inl x) ≠ .inr () := by rw [← he]; exact e.injective.ne Sum.inl_ne_inr
  generalize hz : e (.inl x) = z at hn
  rcases z with z | u
  · change Sum.inl z = .inl (oldPointEquiv.symm ⟨e (.inl x), _⟩)
    simp only [hz]
    rfl
  · exact (hn (congrArg Sum.inr (Subsingleton.elim _ _))).elim

theorem pointInsert_iso_root [Finite α] [Finite β] (f : Perm α) (g : Perm β)
    (a : α) (b : β) (e : α ⊕ Unit ≃ β ⊕ Unit) (he : e (.inr ()) = .inr ())
    (hv : Function.Semiconj e (pointInsert f a) (pointInsert g b)) :
    removePoint e he a = b := by
  apply Sum.inl.inj
  apply (pointInsert g b).injective
  rw [← removePoint_apply e he, ← hv, pointInsert_at, he, pointInsert_at]

theorem pointInsert_iso_rotation [Finite α] [Finite β] (f : Perm α) (g : Perm β)
    (a : α) (b : β) (e : α ⊕ Unit ≃ β ⊕ Unit) (he : e (.inr ()) = .inr ())
    (hv : Function.Semiconj e (pointInsert f a) (pointInsert g b)) :
    Function.Semiconj (removePoint e he) f g := by
  intro x
  apply Sum.inl.inj
  by_cases hx : x = a
  · subst x
    have hh := hv (.inr ())
    rw [pointInsert_new, removePoint_apply e he, he, pointInsert_new] at hh
    rw [pointInsert_iso_root f g a b e he hv]
    exact hh
  · have hx' : removePoint e he x ≠ b := by
      rw [← pointInsert_iso_root f g a b e he hv]
      exact (removePoint e he).injective.ne hx
    have hh := hv (.inl x)
    rw [pointInsert_other _ _ _ hx, removePoint_apply e he, removePoint_apply e he,
      pointInsert_other _ _ _ hx'] at hh
    exact hh

#print axioms pointInsert_iso_rotation
end CriticalFK.P73
