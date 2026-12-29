import CriticalFK.P73RootCapEncoding
import CriticalFK.P73ChordRecognition

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv P84

variable {n : ℕ+} (B : Finset (Edge n)) (r : Dart n) (hr : r.1 ∉ B)

def insertedRoot : retainedDarts (insert r.1 B) := ⟨r, Finset.mem_insert_self _ _⟩

theorem insertedFlip_invol (x : retainedDarts (insert r.1 B)) :
    submapFlip (insert r.1 B) (submapFlip (insert r.1 B) x) = x :=
  Subtype.ext (edgeFlip_involutive' x.val)

theorem insertedRoot_ne : submapFlip (insert r.1 B) (insertedRoot B r) ≠ insertedRoot B r :=
  fun he => edgeFlip_ne' r (congrArg Subtype.val he)

include hr in
theorem inserted_open_iff (x : retainedDarts (insert r.1 B)) :
    x ≠ submapFlip (insert r.1 B) (insertedRoot B r) ↔ x.val ∈ capSubset (retainedDarts B) r := by
  constructor
  · intro hn
    rcases Finset.mem_insert.mp x.property with h | h
    · rcases edge_dart_cases r x.val h with he | he
      · exact Or.inr he
      · exact (hn (Subtype.ext he)).elim
    · exact Or.inl h
  · rintro (h | h) he
    · have he' : x.val = edgeFlip n r := congrArg Subtype.val he
      change x.val.1 ∈ B at h
      exact hr (by simpa only [he', P70.edgeFlip_apply] using h)
    · have he' : r = edgeFlip n r := h.symm.trans (congrArg Subtype.val he)
      exact edgeFlip_ne' r he'.symm

def openedToCap :
    {x : retainedDarts (insert r.1 B) // x ≠ submapFlip (insert r.1 B) (insertedRoot B r)} ≃
      capSubset (retainedDarts B) r :=
  ((Equiv.refl (retainedDarts (insert r.1 B))).subtypeEquiv (inserted_open_iff B r hr)).trans
    (nestedSubsetEquiv (retainedDarts (insert r.1 B)) (capSubset (retainedDarts B) r)
      (by
        intro x hx
        rcases hx with hx | hx
        · exact Finset.mem_insert_of_mem hx
        · exact hx ▸ Finset.mem_insert_self _ _))

theorem openedToCap_rotation (σ : Rotation n) :
    Function.Semiconj (openedToCap B r hr)
      (returnPerm (submapRotation σ (insert r.1 B)) {x | x ≠ submapFlip (insert r.1 B) (insertedRoot B r)})
      (returnPerm σ (capSubset (retainedDarts B) r)) := by
  have hsub : capSubset (retainedDarts B) r ⊆ retainedDarts (insert r.1 B) := by
    intro x hx
    rcases hx with hx | hx
    · exact Finset.mem_insert_of_mem hx
    · exact hx ▸ Finset.mem_insert_self _ _
  have hh := returnPerm_congr (submapRotation σ (insert r.1 B)) (submapRotation σ (insert r.1 B))
    (Equiv.refl _) (fun _ => rfl) {x | x ≠ submapFlip (insert r.1 B) (insertedRoot B r)}
    {x | x.val ∈ capSubset (retainedDarts B) r} (inserted_open_iff B r hr)
  have hn := returnPerm_nested σ (retainedDarts (insert r.1 B)) (capSubset (retainedDarts B) r) hsub
  intro x
  exact (congrArg (nestedSubsetEquiv _ _ hsub) (hh x)).trans (hn _)

theorem openedToCap_flip :
    Function.Semiconj (openedToCap B r hr)
      (openedFlipSub (submapFlip (insert r.1 B)) (insertedRoot B r) (insertedFlip_invol B r))
      (capSubsetFlip B r hr) := by
  intro x
  by_cases hx : x.val = insertedRoot B r
  · have hx' : x = openedRoot (submapFlip (insert r.1 B)) (insertedRoot B r) (insertedRoot_ne B r) :=
      Subtype.ext hx
    subst x
    have he : openedToCap B r hr (openedRoot (submapFlip (insert r.1 B)) (insertedRoot B r) (insertedRoot_ne B r)) =
        capSubsetRoot _ r := rfl
    rw [he, capSubsetFlip_root]
    apply Subtype.ext
    change (openedFlip (submapFlip (insert r.1 B)) (insertedRoot B r) (insertedRoot B r)).val = r
    exact congrArg Subtype.val (openedFlip_root (submapFlip (insert r.1 B)) (insertedRoot B r))
  · have hm : (openedToCap B r hr x).val.1 ∈ B := by
      exact ((openedToCap B r hr x).property).resolve_right (fun he => hx (Subtype.ext he))
    apply Subtype.ext
    rw [capSubsetFlip_old _ _ _ _ hm]
    exact congrArg Subtype.val (openedFlip_other _ _ (insertedFlip_invol B r) (insertedRoot_ne B r) x.val hx x.property)

theorem chord_of_capSubset (σ : Rotation n) (cr : Dart n → Prop) (hcr : ¬ cr (edgeFlip n r))
    (hs : ¬ (submapBoundary σ (insert r.1 B)).SameCycle (insertedRoot B r)
      (submapFlip (insert r.1 B) (insertedRoot B r)))
    {q : ℕ} (D : Disk q)
    (H : CapEncoding D (returnPerm σ (capSubset (retainedDarts B) r)) (capSubsetFlip B r hr)
      (fun x => cr x.val) (capSubsetRoot _ r)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ q+1 ∧ ∃ e : ChordDart D ≃ retainedDarts (insert r.1 B),
      Iso (chordFlip D) (chordFace D k) (chordCrossed D) (submapFlip (insert r.1 B))
        (submapBoundary σ (insert r.1 B)) (fun x => cr x.val) e ∧
          (e (.inl (.inr ()))).val = r := by
  let a := submapFlip (insert r.1 B)
  let v := submapRotation σ (insert r.1 B)
  let u := insertedRoot B r
  have ht : v (a u) ≠ a u := by
    intro hf
    have hi : v.symm (a u) = a u := by
      apply v.injective
      rw [apply_symm_apply]
      exact hf.symm
    have hh : (submapBoundary σ (insert r.1 B)) u = a u := hi
    exact hs (hh ▸ Perm.SameCycle.apply_right (.rfl : (submapBoundary σ (insert r.1 B)).SameCycle u u))
  let e := openedToCap B r hr
  have hrot : Function.Semiconj e.symm (returnPerm σ (capSubset (retainedDarts B) r))
      (returnPerm v {x | x ≠ a u}) := by
    intro x
    apply e.injective
    rw [apply_symm_apply, openedToCap_rotation, apply_symm_apply]
  have hflip : Function.Semiconj e.symm (capSubsetFlip B r hr) (openedFlipSub a u (insertedFlip_invol B r)) := by
    intro x
    apply e.injective
    rw [apply_symm_apply, openedToCap_flip, apply_symm_apply]
  let H' : CapEncoding D (returnPerm v {x | x ≠ a u}) (openedFlipSub a u (insertedFlip_invol B r))
      (fun x => cr x.val.val) (openedRoot a u (insertedRoot_ne B r)) := {
    e := H.e.trans e.symm
    rotation := by
      intro x
      change e.symm (H.e (capRotation D x)) = _
      rw [H.rotation, hrot]
      rfl
    flip := by
      intro x
      change e.symm (H.e (capFlip D x)) = _
      rw [H.flip, hflip]
      rfl
    crossed := H.crossed
    root := by
      apply e.injective
      change e (e.symm (H.e (.inr ()))) = _
      rw [apply_symm_apply, H.root]
      rfl }
  obtain ⟨k, hk, hle, f, hf, hroot⟩ := chord_from_opened_cap a v u
    (insertedFlip_invol B r) (insertedRoot_ne B r) D (fun x => cr x.val) ht hcr hs H'
  exact ⟨k, hk, hle, f, hf, congrArg Subtype.val hroot⟩

#print axioms chord_of_capSubset
end CriticalFK.P73
