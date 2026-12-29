import CriticalFK.P73BridgeAssemblyDisk
import CriticalFK.P84Weights

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {α β : Type} [Finite α] [Finite β]

theorem sum_sameCycle_left (f : Perm α) (g : Perm β) (a b : α) :
    Perm.SameCycle (sumCongr f g) (.inl a) (.inl b) ↔ f.SameCycle a b :=
  (sameCycle_semiconj_iff f (sumCongr f g) Sum.inl Sum.inl_injective (fun _ => rfl) a b).symm

theorem sum_sameCycle_right (f : Perm α) (g : Perm β) (a b : β) :
    Perm.SameCycle (sumCongr f g) (.inr a) (.inr b) ↔ g.SameCycle a b :=
  (sameCycle_semiconj_iff g (sumCongr f g) Sum.inr Sum.inr_injective (fun _ => rfl) a b).symm

theorem crossed_not_root (f : Perm α) (P : α → Prop) (r a : α)
    (h : crossedCycleSize f P r = 0) (ha : P a) : ¬ f.SameCycle r a := by
  intro hr
  have hn : Nonempty {b : α // f.SameCycle r b ∧ P b} := ⟨⟨a, hr, ha⟩⟩
  have hh := Nat.card_pos (α := {b : α // f.SameCycle r b ∧ P b})
  change 0 < crossedCycleSize f P r at hh
  omega

def capCrossedEquiv (P : α → Prop) : {a : α // P a} ≃ {a : α ⊕ Unit // capPredicate P a} :=
  Equiv.ofBijective (fun a => ⟨.inl a.val, a.property⟩) ⟨by
    intro a b h
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)), by
    rintro ⟨a | u, ha⟩
    · exact ⟨⟨a, ha⟩, rfl⟩
    · exact ha.elim⟩

theorem lps_pointPrepend (f g : Perm α) (P : α → Prop) (a : α) :
    P84.lps (sumCongr g (Equiv.refl Unit)) (pointPrepend f a) (capPredicate P) =
      P84.lps g f P := by
  unfold P84.lps
  apply Nat.card_congr
  apply Equiv.symm
  apply Quot.congr (capCrossedEquiv P)
  intro x y
  change (f.SameCycle x.val y.val ∨ g x.val = y.val) ↔
    ((pointPrepend f a).SameCycle (.inl x.val) (.inl y.val) ∨
      (Sum.inl (g x.val) : α ⊕ Unit) = .inl y.val)
  rw [pointPrepend_old_old, Sum.inl.injEq]

theorem enc_loopCount {n : ℕ+} {T : Decorated n} {φ ν : Perm α} {P : α → Prop} {r : α}
    (e : P72.Enc T φ ν P r) : loopCount T = P84.lps φ ν P := by
  rw [P84.loopCount_eq]
  exact P84.lps_iso e.e ⟨e.flip, e.face, e.crossed⟩

theorem cap_loops {p : ℕ} (D : Disk p) :
    P84.lps (capFlip D) (capFace D) (capCrossed D) = diskLoops D := by
  cases D with
  | inl u =>
    have he : IsEmpty {a : CapDart (.inl u : Disk p) // capCrossed (.inl u) a} := by
      refine ⟨?_⟩
      rintro ⟨a | v, ha⟩
      · exact Fin.elim0 a
      · exact ha
    change Nat.card _ = 0
    exact Nat.card_of_isEmpty
  | inr D =>
    rw [capFace_positive]
    change P84.lps (sumCongr (edgeFlip D.1) (Equiv.refl Unit))
      (pointPrepend (faceRotation (representative D.2.val).1.val) (root D.1))
      (capPredicate (fun a => a.1 ∈ (representative D.2.val).2)) = loopCount _
    rw [lps_pointPrepend, P84.loopCount_eq]

#print axioms lps_pointPrepend
#print axioms cap_loops
end CriticalFK.P73
