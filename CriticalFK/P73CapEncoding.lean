import CriticalFK.P73BridgeAssemblyLoops

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv

variable {α β : Type} [Finite α] [Finite β]

theorem pointInsert_congr (f : Perm α) (g : Perm β) (e : α ≃ β)
    (h : Function.Semiconj e f g) (a : α) (b : β) (hab : e a = b) :
    Function.Semiconj (sumCongr e (Equiv.refl Unit)) (pointInsert f a) (pointInsert g b) := by
  rintro (x | u)
  · by_cases hx : x = a
    · subst x
      rw [pointInsert_at]
      change Sum.inr () = pointInsert g b (.inl (e a))
      rw [hab, pointInsert_at]
    · have hx' : e x ≠ b := by rw [← hab]; exact fun he => hx (e.injective he)
      rw [pointInsert_other _ _ _ hx]
      change Sum.inl (e (f x)) = pointInsert g b (.inl (e x))
      rw [pointInsert_other _ _ _ hx', h]
  · cases u
    rw [pointInsert_new]
    change Sum.inl (e (f a)) = pointInsert g b (.inr ())
    rw [pointInsert_new, h, hab]

structure CapEncoding {p : ℕ} (D : Disk p) {α : Type} (σ φ : Perm α) (P : α → Prop) (r : α) where
  e : CapDart D ≃ α
  rotation : Function.Semiconj e (capRotation D) σ
  flip : Function.Semiconj e (capFlip D) φ
  crossed : ∀ a, capCrossed D a ↔ P (e a)
  root : e (.inr ()) = r

theorem cap_diskOfDecorated {n : ℕ+} {p : ℕ} (T : Decorated n) (h : IsDisk p T) :
    Nonempty (CapEncoding (diskOfDecorated T h)
      (pointInsert T.1.val (root n)) (sumCongr (edgeFlip n) (Equiv.refl Unit))
      (capPredicate (fun a => a.1 ∈ T.2)) (.inr ())) := by
  obtain ⟨e, hr, hf, hv, hx⟩ := representative_mk_isom T
  refine ⟨⟨sumCongr e (Equiv.refl Unit), ?_, ?_, ?_, rfl⟩⟩
  · exact pointInsert_congr _ _ e hv _ _ hr
  · rintro (a | u)
    · exact congrArg Sum.inl (hf a)
    · rfl
  · rintro (a | u)
    · exact hx a
    · rfl

#print axioms cap_diskOfDecorated
end CriticalFK.P73
