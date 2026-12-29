import CriticalFK.P73PointRemoval

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03

variable {p q : ℕ} {D : Disk p} {E : Disk q}

theorem capEncoding_face (e : CapEncoding D (capRotation E) (capFlip E) (capCrossed E) (.inr ())) :
    Function.Semiconj e.e (capFace D) (capFace E) := by
  intro x
  apply (capRotation E).injective
  change capRotation E (e.e ((capRotation D).symm (capFlip D x))) =
    capRotation E ((capRotation E).symm (capFlip E (e.e x)))
  rw [← e.rotation, apply_symm_apply, apply_symm_apply, e.flip]

theorem capEncoding_perimeter
    (e : CapEncoding D (capRotation E) (capFlip E) (capCrossed E) (.inr ())) : p = q := by
  have he : cycleSize (capFace D) (.inr ()) = cycleSize (capFace E) (.inr ()) := by
    apply Nat.card_congr
    apply Equiv.subtypeEquiv e.e
    intro x
    have hh := sameCycle_semiconj_iff (capFace D) (capFace E) e.e e.e.injective
      (capEncoding_face e) (.inr ()) x
    simpa only [e.root] using hh
  rw [capFace_root_size, capFace_root_size] at he
  omega

theorem capEncoding_eq {E : Disk p}
    (e : CapEncoding D (capRotation E) (capFlip E) (capCrossed E) (.inr ())) : D = E := by
  rcases D with u | D <;> rcases E with v | E
  · exact congrArg Sum.inl (Subsingleton.elim _ _)
  · exact (Nat.ne_of_gt E.2.property.1 u.2).elim
  · exact (Nat.ne_of_gt D.2.property.1 v.2).elim
  · apply congrArg Sum.inr
    let e0 : Dart D.1 ⊕ Unit ≃ Dart E.1 ⊕ Unit := e.e
    have hr0 : e0 (.inr ()) = .inr () := e.root
    let f : Dart D.1 ≃ Dart E.1 := removePoint e0 hr0
    have hold : ∀ x, e0 (.inl x) = .inl (f x) := removePoint_apply e0 hr0
    have hv0 : Function.Semiconj e0 (pointInsert (representative D.2.val).1.val (root D.1))
        (pointInsert (representative E.2.val).1.val (root E.1)) := e.rotation
    have hf (x : Dart D.1) : f (edgeFlip D.1 x) = edgeFlip E.1 (f x) := by
      apply Sum.inl.inj
      have hh := e.flip (.inl x)
      change e0 (.inl (edgeFlip D.1 x)) = sumCongr (edgeFlip E.1) (Equiv.refl Unit) (e0 (.inl x)) at hh
      rw [hold, hold] at hh
      exact hh
    have hv : Function.Semiconj f (representative D.2.val).1.val (representative E.2.val).1.val :=
      pointInsert_iso_rotation _ _ _ _ e0 hr0 hv0
    have hr : f (root D.1) = root E.1 := pointInsert_iso_root _ _ _ _ e0 hr0 hv0
    refine P84.disk_ext D E f ⟨hf, ?_, ?_⟩ hr
    · intro x
      apply (representative E.2.val).1.val.injective
      rw [← hv, P72.rot_face, P72.rot_face, hf]
    · intro x
      have hh := e.crossed (.inl x)
      change x.1 ∈ (representative D.2.val).2 ↔
        Sum.elim (fun y : Dart E.1 => y.1 ∈ (representative E.2.val).2) (fun _ : Unit => False)
          (e0 (.inl x)) at hh
      rw [hold] at hh
      exact hh

#print axioms capEncoding_perimeter
#print axioms capEncoding_eq
end CriticalFK.P73
