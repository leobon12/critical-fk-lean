import CriticalFK.P73PointDeletion
import CriticalFK.P73SplitRecognition
import CriticalFK.P84Shape

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv ST1 S03 P84

variable {α : Type} [Finite α] (a σ : Perm α) (r : α)
  (hinv : ∀ x, a (a x) = x) (hne : a r ≠ r)

def openedFlip : Perm α := @swap α (Classical.decEq _) r (a r) * a

theorem openedFlip_root : openedFlip a r r = r := by simp [openedFlip]
theorem openedFlip_tip (hi : ∀ x, a (a x) = x) : openedFlip a r (a r) = a r := by simp [openedFlip, hi]

include hinv hne in
theorem openedFlip_other (x : α) (hx : x ≠ r) (ht : x ≠ a r) : openedFlip a r x = a x := by
  change swap r (a r) (a x) = a x
  apply swap_apply_of_ne_of_ne
  · intro he
    exact ht ((hinv x).symm.trans (congrArg a he))
  · exact fun he => hx (a.injective he)

def openedFlipSub (hi : ∀ x, a (a x) = x) : Perm {x : α // x ≠ a r} :=
  (openedFlip a r).subtypePerm (fun x => by
    have hh : openedFlip a r x ≠ openedFlip a r (a r) ↔ x ≠ a r :=
      (openedFlip a r).injective.ne_iff
    simpa only [openedFlip_tip a r hi] using hh)

def openedRoot : {x : α // x ≠ a r} := ⟨r, hne.symm⟩

include hinv hne in
theorem openedFlip_reinsert :
    Function.Semiconj (deletePointEquiv (a r))
      (sumCongr (openedFlipSub a r hinv) (Equiv.refl Unit) *
        @swap ({x : α // x ≠ a r} ⊕ Unit) (Classical.decEq _) (.inl (openedRoot a r hne)) (.inr ())) a := by
  letI : DecidableEq ({x : α // x ≠ a r} ⊕ Unit) := Classical.decEq _
  rintro (x | u)
  · by_cases hx : x = openedRoot a r hne
    · subst x
      simp only [Perm.mul_apply, swap_apply_left, sumCongr_apply, Sum.map_inr]
      rfl
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by exact fun he => hx (Sum.inl.inj he)) Sum.inl_ne_inr]
      change openedFlip a r x.val = a x.val
      exact openedFlip_other a r hinv hne x.val (fun he => hx (Subtype.ext he)) x.property
  · cases u
    rw [Perm.mul_apply, swap_apply_right]
    change openedFlip a r r = a (a r)
    rw [openedFlip_root, hinv]

include hinv hne in
theorem chord_from_opened_cap {s : ℕ} (D : Disk s) (cr : α → Prop)
    (ht : σ (a r) ≠ a r) (hcr : ¬ cr (a r))
    (hsep : ¬ (σ⁻¹ * a).SameCycle r (a r))
    (H : CapEncoding D (returnPerm σ {x | x ≠ a r}) (openedFlipSub a r hinv)
      (fun x => cr x.val) (openedRoot a r hne)) :
    ∃ k : ℕ, 0 < k ∧ k ≤ s+1 ∧ ∃ e : ChordDart D ≃ α,
      Iso (chordFlip D) (chordFace D k) (chordCrossed D) a (σ⁻¹ * a) cr e ∧
        e (.inl (.inr ())) = r := by
  let u := deletePointPred σ (a r) ht
  let b := H.e.symm u
  let f := (sumCongr H.e (Equiv.refl Unit)).trans (deletePointEquiv (a r))
  have hrot : Function.Semiconj f (pointInsert (capRotation D) b) σ := by
    intro x
    change deletePointEquiv (a r) (sumCongr H.e (Equiv.refl Unit) _) = _
    rw [pointInsert_congr _ _ H.e H.rotation b u (H.e.apply_symm_apply u),
      deletePoint_reinsert σ (a r) ht]
    rfl
  have hflip : Function.Semiconj f (chordFlip D) a := by
    rintro ((x | v) | v)
    · rw [chordFlip_old]
      have hh := congrArg Subtype.val (H.flip (.inl x))
      have hx : (H.e (.inl x)).val ≠ r := by
        intro he
        have he' : H.e (.inl x) = H.e (.inr ()) := by
          rw [H.root]
          exact Subtype.ext he
        exact Sum.inl_ne_inr (H.e.injective he')
      change (H.e (.inl (diskFlipPerm D x))).val = a (H.e (.inl x)).val
      exact hh.trans (openedFlip_other a r hinv hne _ hx (H.e (.inl x)).property)
    · cases v
      rw [chordFlip_root]
      change a r = a (H.e (.inr ())).val
      rw [H.root]; rfl
    · cases v
      rw [chordFlip_new]
      change (H.e (.inr ())).val = a (a r)
      rw [H.root, hinv]; rfl
  have hr : f (.inl (.inr ())) = r := by
    change (H.e (.inr ())).val = r
    rw [H.root]; rfl
  have ht' : f (.inr ()) = a r := rfl
  let q : Perm (ChordDart D) := (pointInsert (capRotation D) b)⁻¹ * chordFlip D
  have hface : Function.Semiconj f q (σ⁻¹ * a) := by
    intro x
    exact ((hrot.inverses_right (pointInsert (capRotation D) b).right_inv σ.left_inv) _).trans
      (congrArg σ.symm (hflip x))
  have hq : q = pointPrepend (capFace D) b *
      @swap (ChordDart D) (Classical.decEq _) (.inl (.inr ())) (.inr ()) := by
    dsimp [q, chordFlip]
    rw [← mul_assoc, pointInsert_inv_mul]
    rfl
  have hqs : ¬ q.SameCycle (.inl (.inr ())) (.inr ()) := by
    intro hh
    have hh' := (sameCycle_semiconj_iff q (σ⁻¹ * a) f f.injective hface _ _).mp hh
    rw [hr, ht'] at hh'
    exact hsep hh'
  rw [hq] at hqs
  obtain ⟨k, hk, hle, hb, he⟩ := split_recognition (capFace D) (.inr ()) b hqs
  have hbound : k ≤ s+1 := by rwa [← cycleSize_eq_period, capFace_root_size] at hle
  refine ⟨k, hk, hbound, f, ⟨hflip, ?_, ?_⟩, hr⟩
  · have hsame : chordFace D k = q := by rw [hq, he, chordFace_eq]
    intro x
    rw [hsame]
    exact hface x
  · rintro (x | u)
    · exact H.crossed x
    · exact iff_of_false id hcr

#print axioms chord_from_opened_cap
end CriticalFK.P73
