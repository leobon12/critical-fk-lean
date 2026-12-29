import CriticalFK.ST1Combinatorics
import Mathlib.SetTheory.Cardinal.Finite

/-! Components of a relation graph are the classes of the generated equivalence
relation; maps between them need only be checked on the generating relation. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

theorem reachable_eqvGen {α : Type} (r : α → α → Prop) {a b : α}
    (h : (relationGraph r).Reachable a b) : Relation.EqvGen r a b := by
  rcases h with ⟨p⟩
  induction p with
  | nil => exact .refl _
  | cons hab _ ih =>
    refine .trans _ _ _ ?_ ih
    rcases hab.2 with h | h
    · exact .rel _ _ h
    · exact .symm _ _ (.rel _ _ h)

theorem reachable_of_rel {α : Type} (r : α → α → Prop) {a b : α} (h : r a b) :
    (relationGraph r).Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact .rfl
  · exact SimpleGraph.Adj.reachable ⟨hab, Or.inl h⟩

theorem reachable_iff_quot {α : Type} (r : α → α → Prop) (a b : α) :
    (relationGraph r).Reachable a b ↔ Quot.mk r a = Quot.mk r b := by
  constructor
  · intro h; exact Quot.eqvGen_sound (reachable_eqvGen r h)
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ h => exact reachable_of_rel r h
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

def compEquiv {α : Type} (r : α → α → Prop) :
    (relationGraph r).ConnectedComponent ≃ Quot r where
  toFun := Quot.lift (Quot.mk r) (fun _ _ h => (reachable_iff_quot r _ _).1 h)
  invFun := Quot.lift (relationGraph r).connectedComponentMk
    (fun _ _ h => SimpleGraph.ConnectedComponent.sound (reachable_of_rel r h))
  left_inv := by intro x; induction x using Quot.ind; rfl
  right_inv := by intro x; induction x using Quot.ind; rfl

theorem card_comp {α : Type} (r : α → α → Prop)
    [Fintype (relationGraph r).ConnectedComponent] :
    Fintype.card (relationGraph r).ConnectedComponent = Nat.card (Quot r) := by
  rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr (compEquiv r)

/-- Equality of the numbers of classes from two maps, inverse up to the relations. -/
def quotEquiv {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β) (g : β → α)
    (hf : ∀ a b, r a b → Quot.mk s (f a) = Quot.mk s (f b))
    (hg : ∀ a b, s a b → Quot.mk r (g a) = Quot.mk r (g b))
    (hgf : ∀ a, Quot.mk r (g (f a)) = Quot.mk r a)
    (hfg : ∀ b, Quot.mk s (f (g b)) = Quot.mk s b) : Quot r ≃ Quot s where
  toFun := Quot.lift (fun a => Quot.mk s (f a)) hf
  invFun := Quot.lift (fun b => Quot.mk r (g b)) hg
  left_inv := by intro x; induction x using Quot.ind; exact hgf _
  right_inv := by intro x; induction x using Quot.ind; exact hfg _

/-- One additional isolated class. -/
def quotOptionEquiv {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → Option β) (g : β → α) (z : α)
    (hf : ∀ a b, r a b → (f a).map (Quot.mk s) = (f b).map (Quot.mk s))
    (hg : ∀ a b, s a b → Quot.mk r (g a) = Quot.mk r (g b))
    (hz : f z = none)
    (hgf : ∀ a, (match f a with | none => Quot.mk r z | some b => Quot.mk r (g b)) = Quot.mk r a)
    (hfg : ∀ b, (f (g b)).map (Quot.mk s) = some (Quot.mk s b)) : Quot r ≃ Option (Quot s) where
  toFun := Quot.lift (fun a => (f a).map (Quot.mk s)) hf
  invFun
    | none => Quot.mk r z
    | some q => Quot.lift (fun b => Quot.mk r (g b)) hg q
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      have h := hgf a
      change (match (f a).map (Quot.mk s) with
        | none => Quot.mk r z
        | some q => Quot.lift (fun b => Quot.mk r (g b)) hg q) = Quot.mk r a
      cases hfa : f a with
      | none => rw [hfa] at h; exact h
      | some b => rw [hfa] at h; exact h
  right_inv := by
    intro x
    cases x with
    | none => change (f z).map _ = none; rw [hz]; rfl
    | some q => induction q using Quot.ind; exact hfg _

/-- Relations transported by a bijection. -/
def quotCongr {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (e : α ≃ β)
    (h : ∀ a b, r a b ↔ s (e a) (e b)) : Quot r ≃ Quot s :=
  quotEquiv e e.symm (fun _ _ hr => Quot.sound ((h _ _).1 hr))
    (fun a b hs => Quot.sound ((h _ _).2 (by simpa using hs)))
    (fun a => by rw [e.symm_apply_apply]) (fun b => by rw [e.apply_symm_apply])

section
variable {n : ℕ+}

abbrev vrel (σ : Rotation n) : Dart n → Dart n → Prop := fun x y => σ x = y
abbrev crel (σ : Rotation n) (A : Finset (Edge n)) : Dart n → Dart n → Prop :=
  fun x y => σ x = y ∨ (x.1 ∈ A ∧ edgeFlip n x = y)

theorem vertexCount_eq (σ : Rotation n) : vertexCount σ = Nat.card (Quot (vrel σ)) := by
  unfold vertexCount; exact card_comp _
theorem k_eq (σ : Rotation n) (A : Finset (Edge n)) : k σ A = Nat.card (Quot (crel σ A)) := by
  unfold k; exact card_comp _
theorem connected_iff (σ : Rotation n) :
    (∀ x y, (clusterGraph σ Finset.univ).Reachable x y) ↔
      ∀ x y, Quot.mk (crel σ Finset.univ) x = Quot.mk (crel σ Finset.univ) y :=
  forall₂_congr fun x y => reachable_iff_quot _ x y

theorem planar_iff (σ : Rotation n) : Planar σ ↔
    (∀ x y, Quot.mk (crel σ Finset.univ) x = Quot.mk (crel σ Finset.univ) y) ∧
    Nat.card (Quot (vrel σ)) + Nat.card (Quot (vrel (faceRotation σ))) = (n : ℕ) + 2 := by
  rw [Planar, connected_iff, vertexCount_eq, vertexCount_eq]

theorem flip_apply (d : Dart n) : edgeFlip n d = (d.1, !d.2) := by
  rcases d with ⟨e, b⟩; cases b <;> rfl
theorem flip_flip (d : Dart n) : edgeFlip n (edgeFlip n d) = d := by simp [flip_apply]
theorem flip_ne (d : Dart n) : edgeFlip n d ≠ d := by
  rw [flip_apply]; intro h; have := congrArg Prod.snd h; simp at this
theorem face_apply (σ : Rotation n) (d : Dart n) : faceRotation σ d = σ.symm (edgeFlip n d) := rfl
theorem rot_face (σ : Rotation n) (d : Dart n) : σ (faceRotation σ d) = edgeFlip n d := by
  rw [face_apply, Equiv.apply_symm_apply]
end
end CriticalFK.P72
