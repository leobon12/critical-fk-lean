import CriticalFK.P491LoopQuot
import CriticalFK.P84Labels

/-! Identify the flag interfaces with the quotient of crossed Tutte darts. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491
open Equiv ST1 S03 P70 P84

lemma seam_sameCycle {n : ℕ+} (M : Decorated n) (t : Flag n) :
    (tutteNextPerm M).SameCycle (.inl t) (.inl (seam M t)) := by
  have h := (Perm.SameCycle.refl (tutteNextPerm M) (.inl t)).apply_right
  rcases next_cases M t with h₁ | h₁
  · change (tutteNextPerm M).SameCycle (.inl t) (tutteNext M (.inl t)) at h
    rwa [h₁.1] at h
  · have h := h.apply_right
    change (tutteNextPerm M).SameCycle (.inl t)
      (tutteNext M (tutteNext M (.inl t))) at h
    rwa [h₁.1, h₁.2] at h

lemma face_same_comp {n : ℕ+} (M : Decorated n) (t u : Flag n)
    (h : (tutteNextPerm M).SameCycle (.inl t) (.inl u)) : comp M t = comp M u := by
  have he := sameCycle_inv (tutteNextPerm M) (sideTriangle M) (sideTriangle_next M) h
  change triangleOf M t = triangleOf M u at he
  rcases (triangleOf_eq_iff M t u).1 he with rfl | rfl
  · rfl
  · exact (seam_component M t).symm

def flagLoops {n : ℕ+} (M : Decorated n) :
    Interface M.1.val M.2 ≃ LoopSet (tutteFlipPerm M) (tutteNextPerm M) (linkSide M) := by
  let f : Flag n → LoopSet (tutteFlipPerm M) (tutteNextPerm M) (linkSide M) :=
    fun t => Quot.mk _ ⟨.inl t, t, rfl⟩
  have hf₁ : ∀ t, f (across M.1.val 1 t) = f t := by
    intro t
    symm
    apply Quot.sound
    exact Or.inr rfl
  have hf₂ : ∀ t, f (seam M t) = f t := by
    intro t
    symm
    apply Quot.sound
    exact Or.inl (seam_sameCycle M t)
  let g : {a : TutteSide M // linkSide M a} → Interface M.1.val M.2 :=
    fun a => match a with
    | ⟨.inl t, _⟩ => comp M t
    | ⟨.inr q, h⟩ => False.elim (by obtain ⟨t, h⟩ := h; cases h)
  refine ⟨Quot.lift f (fun t u h =>
    reachable_invariant (interfaceGraph M.1.val M.2) f (fun t u h => ?_) h),
    Quot.lift g ?_, ?_, ?_⟩
  · rcases h.2 with (h | h) | (h | h)
    · rw [← h]; exact (hf₁ t).symm
    · rw [← h]; exact (hf₂ t).symm
    · rw [← h]; exact hf₁ u
    · rw [← h]; exact hf₂ u
  · rintro ⟨a, ⟨t, rfl⟩⟩ ⟨b, ⟨u, rfl⟩⟩ (h | h)
    · exact face_same_comp M t u h
    · change Sum.inl (across M.1.val 1 t) = Sum.inl u at h
      obtain rfl := Sum.inl.inj h
      exact (link_component M t).symm
  · rintro ⟨t⟩; rfl
  · rintro ⟨a, ⟨t, rfl⟩⟩; rfl

lemma flagLoops_mk {n : ℕ+} (M : Decorated n) (t : Flag n) :
    flagLoops M (comp M t) = Quot.mk _ ⟨.inl t, t, rfl⟩ := rfl

end CriticalFK.P491
