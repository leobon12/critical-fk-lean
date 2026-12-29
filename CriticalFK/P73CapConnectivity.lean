import CriticalFK.P73CappedDisks
import CriticalFK.P72Encode

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

abbrev rotationRelation {α : Type} (s f : Perm α) : α → α → Prop :=
  fun x y => s x = y ∨ f x = y

theorem pointInsert_relation_path {α : Type} [Finite α] (f : Perm α) (a : α)
    (R : α ⊕ Unit → α ⊕ Unit → Prop) (hR : ∀ x, R x (pointInsert f a x)) (x : α) :
    Quot.mk R (.inl x) = Quot.mk R (.inl (f x)) := by
  by_cases h : x = a
  · subst x
    have h₁ := Quot.sound (hR (.inl a))
    have h₂ := Quot.sound (hR (.inr ()))
    rw [pointInsert_at] at h₁
    rw [pointInsert_new] at h₂
    exact h₁.trans h₂
  · have hx := Quot.sound (hR (.inl x))
    rwa [pointInsert_other f a x h] at hx

theorem cap_connected {p : ℕ} (D : Disk p) (x y : CapDart D) :
    Quot.mk (rotationRelation (capRotation D) (capFlip D)) x =
      Quot.mk (rotationRelation (capRotation D) (capFlip D)) y := by
  cases D with
  | inl u =>
    rcases x with x | ⟨⟩
    · exact Fin.elim0 x
    rcases y with y | ⟨⟩
    · exact Fin.elim0 y
    rfl
  | inr D =>
    let T := representative D.2.val
    let R := rotationRelation (capRotation (.inr D)) (capFlip (.inr D))
    have hv (a : Dart D.1) : Quot.mk R (.inl a) = Quot.mk R (.inl (T.1.val a)) :=
      pointInsert_relation_path T.1.val (root D.1) R (fun _ => Or.inl rfl) a
    have he (a : Dart D.1) : Quot.mk R (.inl a) = Quot.mk R (.inl (edgeFlip D.1 a)) :=
      Quot.sound (Or.inr rfl)
    let q : Quot (P72.crel T.1.val Finset.univ) → Quot R :=
      Quot.lift (fun a => Quot.mk R (.inl a)) (by
        rintro a b (rfl | ⟨_, rfl⟩)
        · exact hv a
        · exact he a)
    have hroot (a : Dart D.1) : Quot.mk R (.inl a) = Quot.mk R (.inl (root D.1)) :=
      congrArg q ((P72.connected_iff T.1.val).mp T.1.property.1 a (root D.1))
    have hn : Quot.mk R (.inl (root D.1)) = Quot.mk R (.inr ()) :=
      Quot.sound (Or.inl (pointInsert_at T.1.val (root D.1)))
    have hall (a : CapDart (.inr D)) : Quot.mk R a = Quot.mk R (.inr ()) := by
      rcases a with a | ⟨⟩
      · exact (hroot a).trans hn
      · rfl
    exact (hall x).trans (hall y).symm

theorem rotation_connected_to_faces {α : Type} (s f : Perm α)
    (hc : ∀ x y, Quot.mk (rotationRelation s f) x = Quot.mk (rotationRelation s f) y) :
    ∀ x y, Quot.mk (P72.conn f (s⁻¹ * f)) x = Quot.mk (P72.conn f (s⁻¹ * f)) y := by
  let R := P72.conn f (s⁻¹ * f)
  have hf (x : α) : Quot.mk R x = Quot.mk R (f x) := Quot.sound (Or.inr rfl)
  have hs (x : α) : Quot.mk R x = Quot.mk R (s x) := by
    have he : Quot.mk R (f.symm (s x)) = Quot.mk R x := by
      apply Quot.sound
      left
      change s.symm (f (f.symm (s x))) = x
      rw [apply_symm_apply, symm_apply_apply]
    exact he.symm.trans (by simpa only [apply_symm_apply] using hf (f.symm (s x)))
  let q : Quot (rotationRelation s f) → Quot R := Quot.lift (Quot.mk R) (by
    rintro a b (rfl | rfl)
    · exact hs a
    · exact hf a)
  exact fun x y => congrArg q (hc x y)

#print axioms cap_connected
#print axioms rotation_connected_to_faces
end CriticalFK.P73
