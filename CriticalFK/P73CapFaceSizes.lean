import CriticalFK.P73CycleSizes
import CriticalFK.P73CappedDisks

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {α : Type} [Finite α]

def capPredicate (P : α → Prop) : α ⊕ Unit → Prop := Sum.elim P (fun _ => False)

theorem pointPrepend_root_old (f : Perm α) (a x : α) :
    (pointPrepend f a).SameCycle (.inr ()) (.inl x) ↔ f.SameCycle a x := by
  rw [pointPrepend_eq, pointInsert_sameCycle]
  exact Perm.sameCycle_symm_apply_left

theorem pointPrepend_old_old (f : Perm α) (a x y : α) :
    (pointPrepend f a).SameCycle (.inl x) (.inl y) ↔ f.SameCycle x y := by
  rw [pointPrepend_eq, pointInsert_sameCycle]
  rfl

theorem pointPrepend_old_new (f : Perm α) (a x : α) :
    (pointPrepend f a).SameCycle (.inl x) (.inr ()) ↔ f.SameCycle a x := by
  rw [Perm.sameCycle_comm, pointPrepend_root_old]

theorem cycleSize_pointPrepend_root (f : Perm α) (a : α) :
    cycleSize (pointPrepend f a) (.inr ()) = cycleSize f a + 1 := by
  unfold cycleSize
  rw [card_sum_subtype]
  have hl := Nat.card_congr (Equiv.subtypeEquivRight (pointPrepend_root_old f a))
  rw [hl]
  congr 1
  have e : {u : Unit // (pointPrepend f a).SameCycle (.inr ()) (.inr u)} ≃ Unit :=
    Equiv.subtypeUnivEquiv (fun u => by cases u; exact Perm.SameCycle.rfl)
  rw [Nat.card_congr e]
  simp

theorem crossedCycleSize_pointPrepend_root (f : Perm α) (a : α) (P : α → Prop) :
    crossedCycleSize (pointPrepend f a) (capPredicate P) (.inr ()) = crossedCycleSize f P a := by
  unfold crossedCycleSize
  rw [card_sum_subtype]
  have hl := Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    and_congr (pointPrepend_root_old f a x) (Iff.rfl (a := P x))))
  change Nat.card {x // (pointPrepend f a).SameCycle (.inr ()) (.inl x) ∧ P x} +
    Nat.card {u : Unit // (pointPrepend f a).SameCycle (.inr ()) (.inr u) ∧ False} = _
  rw [hl]
  simp

theorem cycleSize_pointPrepend_other (f : Perm α) (a x : α) (hx : ¬ f.SameCycle a x) :
    cycleSize (pointPrepend f a) (.inl x) = cycleSize f x := by
  unfold cycleSize
  rw [card_sum_subtype]
  rw [Nat.card_congr (Equiv.subtypeEquivRight (pointPrepend_old_old f a x))]
  letI hn : IsEmpty {u : Unit // (pointPrepend f a).SameCycle (.inl x) (.inr u)} :=
    ⟨fun ⟨u, hu⟩ => by cases u; exact hx ((pointPrepend_old_new f a x).mp hu)⟩
  rw [Nat.card_of_isEmpty (α := {u : Unit // (pointPrepend f a).SameCycle (.inl x) (.inr u)}), Nat.add_zero]

theorem crossedCycleSize_pointPrepend_other (f : Perm α) (a x : α) (P : α → Prop) :
    crossedCycleSize (pointPrepend f a) (capPredicate P) (.inl x) = crossedCycleSize f P x := by
  unfold crossedCycleSize
  rw [card_sum_subtype]
  change Nat.card {y // (pointPrepend f a).SameCycle (.inl x) (.inl y) ∧ P y} +
    Nat.card {u : Unit // (pointPrepend f a).SameCycle (.inl x) (.inr u) ∧ False} = _
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun y =>
    and_congr_left (fun _ => pointPrepend_old_old f a x y)))]
  simp

def capCrossed {p : ℕ} (D : Disk p) : CapDart D → Prop := capPredicate (diskCrossed D)

theorem capFace_root_size {p : ℕ} (D : Disk p) : cycleSize (capFace D) (.inr ()) = p + 1 := by
  cases D with
  | inl u =>
    have hp := u.property
    subst p
    have e : {a : CapDart (.inl u) // (capFace (.inl u)).SameCycle (.inr ()) a} ≃ Unit := by
      apply Equiv.ofBijective (fun _ => ())
      constructor
      · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
        rcases a with a | v
        · exact Fin.elim0 a
        rcases b with b | w
        · exact Fin.elim0 b
        exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim _ _))
      · intro v
        exact ⟨⟨.inr (), Perm.SameCycle.rfl⟩, Subsingleton.elim _ _⟩
    change Nat.card _ = 1
    rw [Nat.card_congr e]
    simp
  | inr D =>
    rw [capFace_positive]
    change cycleSize (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1))
      (.inr ()) = p + 1
    rw [cycleSize_pointPrepend_root]
    congr 1
    let e : P72.Enc (representative D.2.val) (edgeFlip D.1)
        (faceRotation (representative D.2.val).1.val)
        (fun a => a.1 ∈ (representative D.2.val).2) (root D.1) :=
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩
    simpa only [e.root] using (enc_face_counts e (root D.1)).1.symm.trans D.2.property.2.1

theorem capFace_root_crossed {p : ℕ} (D : Disk p) :
    crossedCycleSize (capFace D) (capCrossed D) (.inr ()) = 0 := by
  cases D with
  | inl u =>
    letI hn : IsEmpty {a : CapDart (.inl u) //
        (capFace (.inl u)).SameCycle (.inr ()) a ∧ capCrossed (.inl u) a} := by
      refine ⟨?_⟩
      rintro ⟨(a | v), ha⟩
      · exact Fin.elim0 a
      · exact ha.2
    exact Nat.card_of_isEmpty
  | inr D =>
    rw [capFace_positive]
    change crossedCycleSize (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1))
      (capPredicate (fun a => a.1 ∈ (representative D.2.val).2)) (.inr ()) = 0
    rw [crossedCycleSize_pointPrepend_root]
    let e : P72.Enc (representative D.2.val) (edgeFlip D.1)
        (faceRotation (representative D.2.val).1.val)
        (fun a => a.1 ∈ (representative D.2.val).2) (root D.1) :=
      ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, rfl⟩
    simpa only [e.root] using (enc_face_counts e (root D.1)).2.symm.trans D.2.property.2.2.1

#print axioms capFace_root_size
#print axioms capFace_root_crossed
end CriticalFK.P73
