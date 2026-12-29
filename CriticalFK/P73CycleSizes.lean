import CriticalFK.P73JoinedCycles
import CriticalFK.P73AbstractDisk

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α β : Type} [Finite α] [Finite β]

theorem card_sum_subtype (P : α ⊕ β → Prop) :
    Nat.card {x // P x} = Nat.card {a // P (.inl a)} + Nat.card {b // P (.inr b)} := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := P)), Nat.card_sum]

theorem cycleSize_join_root (f : Perm α) (g : Perm β) (a : α) (b : β) :
    cycleSize (joinedPerm f g a b) (.inr b) = cycleSize f a + cycleSize g b := by
  unfold cycleSize
  rw [card_sum_subtype]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight (joinedPerm_root_left f g a b))
  · exact Nat.card_congr (Equiv.subtypeEquivRight (joinedPerm_root_right f g a b))

theorem crossedCycleSize_join_root (f : Perm α) (g : Perm β) (a : α) (b : β)
    (P : α ⊕ β → Prop) :
    crossedCycleSize (joinedPerm f g a b) P (.inr b) =
      crossedCycleSize f (fun x => P (.inl x)) a + crossedCycleSize g (fun y => P (.inr y)) b := by
  unfold crossedCycleSize
  rw [card_sum_subtype]
  congr 1
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
      and_congr_left (fun _ => joinedPerm_root_left f g a b x)))
  · exact Nat.card_congr (Equiv.subtypeEquivRight (fun y =>
      and_congr_left (fun _ => joinedPerm_root_right f g a b y)))

def joinedOtherLeftEquiv (f : Perm α) (g : Perm β) (a : α) (b : β)
    (x : α) (hx : ¬ f.SameCycle a x) (P : α ⊕ β → Prop) :
    {z : α ⊕ β // (joinedPerm f g a b).SameCycle (.inl x) z ∧ P z} ≃
      {z : α // f.SameCycle x z ∧ P (.inl z)} :=
  (Equiv.ofBijective (fun z : {z : α // f.SameCycle x z ∧ P (.inl z)} =>
    (⟨.inl z.val, (joinedPerm_other_left f g a b x hx _).mpr ⟨_, rfl, z.property.1⟩,
      z.property.2⟩ : {z // (joinedPerm f g a b).SameCycle (.inl x) z ∧ P z})) ⟨by
      intro z w h
      exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), by
      rintro ⟨z, hz, hP⟩
      obtain ⟨u, rfl, hu⟩ := (joinedPerm_other_left f g a b x hx z).mp hz
      exact ⟨⟨u, hu, hP⟩, rfl⟩⟩).symm

def joinedOtherRightEquiv (f : Perm α) (g : Perm β) (a : α) (b : β)
    (y : β) (hy : ¬ g.SameCycle b y) (P : α ⊕ β → Prop) :
    {z : α ⊕ β // (joinedPerm f g a b).SameCycle (.inr y) z ∧ P z} ≃
      {z : β // g.SameCycle y z ∧ P (.inr z)} :=
  (Equiv.ofBijective (fun z : {z : β // g.SameCycle y z ∧ P (.inr z)} =>
    (⟨.inr z.val, (joinedPerm_other_right f g a b y hy _).mpr ⟨_, rfl, z.property.1⟩,
      z.property.2⟩ : {z // (joinedPerm f g a b).SameCycle (.inr y) z ∧ P z})) ⟨by
      intro z w h
      exact Subtype.ext (Sum.inr.inj (congrArg Subtype.val h)), by
      rintro ⟨z, hz, hP⟩
      obtain ⟨u, rfl, hu⟩ := (joinedPerm_other_right f g a b y hy z).mp hz
      exact ⟨⟨u, hu, hP⟩, rfl⟩⟩).symm

theorem cycleSize_join_other_left (f : Perm α) (g : Perm β) (a : α) (b : β)
    (x : α) (hx : ¬ f.SameCycle a x) :
    cycleSize (joinedPerm f g a b) (.inl x) = cycleSize f x := by
  simpa only [and_true, cycleSize] using
    Nat.card_congr (joinedOtherLeftEquiv f g a b x hx (fun _ => True))

theorem cycleSize_join_other_right (f : Perm α) (g : Perm β) (a : α) (b : β)
    (y : β) (hy : ¬ g.SameCycle b y) :
    cycleSize (joinedPerm f g a b) (.inr y) = cycleSize g y := by
  simpa only [and_true, cycleSize] using
    Nat.card_congr (joinedOtherRightEquiv f g a b y hy (fun _ => True))

#print axioms cycleSize_join_root
#print axioms joinedOtherLeftEquiv
end CriticalFK.P73
