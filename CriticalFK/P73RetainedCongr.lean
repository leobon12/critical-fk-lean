import CriticalFK.P73RedDiskEncoding

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} {A B : Finset (Edge n)}

def retainedCongr (h : A = B) : retainedDarts A ≃ retainedDarts B :=
  Equiv.subtypeEquivProp (by rw [h])

theorem retainedCongr_val (h : A = B) (x : retainedDarts A) : (retainedCongr h x).val = x.val := rfl

theorem retainedCongr_iso (h : A = B) (σ : Rotation n) (cr : Dart n → Prop) :
    Iso (submapFlip A) (submapBoundary σ A) (fun x => cr x.val)
      (submapFlip B) (submapBoundary σ B) (fun x => cr x.val) (retainedCongr h) := by
  subst B
  have he : retainedCongr (rfl : A = A) = Equiv.refl (retainedDarts A) := by
    apply Equiv.ext
    intro x
    rfl
  rw [he]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

end CriticalFK.P73
