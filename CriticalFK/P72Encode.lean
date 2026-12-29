import CriticalFK.P72Quot
import CriticalFK.P70PairLabels

/-! Maps given by an edge involution and a face permutation on any finite type of
darts, and their labelled realizations. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

section
variable {α : Type} {m : ℕ+}

/-- Vertex rotation of the data (edge involution, face permutation). -/
def vrot (φ ν : Equiv.Perm α) : Equiv.Perm α := ν.symm.trans φ

abbrev step (ν : Equiv.Perm α) : α → α → Prop := fun x y => ν x = y
abbrev conn (φ ν : Equiv.Perm α) : α → α → Prop := fun x y => ν x = y ∨ φ x = y

/-- Connected and of genus zero with `N` edges. -/
def APlanar (φ ν : Equiv.Perm α) (N : ℕ) : Prop :=
  (∀ x y, Quot.mk (conn φ ν) x = Quot.mk (conn φ ν) y) ∧
  Nat.card (Quot (step (vrot φ ν))) + Nat.card (Quot (step ν)) = N + 2

/-- Encoding of a labelled decorated map by abstract data. -/
structure Enc (T : Decorated m) (φ ν : Equiv.Perm α) (P : α → Prop) (a : α) where
  e : Dart m ≃ α
  flip : ∀ x, e (edgeFlip m x) = φ (e x)
  face : ∀ x, e (faceRotation T.1.val x) = ν (e x)
  crossed : ∀ x : Dart m, x.1 ∈ T.2 ↔ P (e x)
  root : e (root m) = a

theorem planar_transfer (σ : Rotation m) (φ ν : Equiv.Perm α) (e : Dart m ≃ α)
    (hf : ∀ x, e (edgeFlip m x) = φ (e x)) (hn : ∀ x, e (faceRotation σ x) = ν (e x)) :
    Planar σ ↔ APlanar φ ν m := by
  have hv : ∀ x, e (σ x) = vrot φ ν (e x) := by
    intro x
    obtain ⟨y, rfl⟩ := (faceRotation σ).surjective x
    rw [rot_face, hf, hn, vrot, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hV : Nat.card (Quot (vrel σ)) = Nat.card (Quot (step (vrot φ ν))) :=
    Nat.card_congr (quotCongr e fun a b => by simp only [vrel, step, ← hv, e.injective.eq_iff])
  have hF : Nat.card (Quot (vrel (faceRotation σ))) = Nat.card (Quot (step ν)) :=
    Nat.card_congr (quotCongr e fun a b => by simp only [vrel, step, ← hn, e.injective.eq_iff])
  have hc : (∀ x y, Quot.mk (crel σ Finset.univ) x = Quot.mk (crel σ Finset.univ) y) ↔
      ∀ x y, Quot.mk (conn φ ν) x = Quot.mk (conn φ ν) y := by
    have f1 : ∀ x, Quot.mk (crel σ Finset.univ) x = Quot.mk _ (edgeFlip m x) := fun x =>
      Quot.sound (Or.inr ⟨Finset.mem_univ _, rfl⟩)
    let E : Quot (crel σ Finset.univ) ≃ Quot (conn φ ν) := quotEquiv e e.symm
      (by
        have f2 : ∀ x, Quot.mk (conn φ ν) x = Quot.mk _ (φ x) := fun x => Quot.sound (Or.inr rfl)
        rintro a b (rfl | ⟨_, rfl⟩)
        · obtain ⟨y, rfl⟩ := (faceRotation σ).surjective a
          rw [rot_face, hf, hn, ← f2]
          have f3 : Quot.mk (conn φ ν) (e y) = Quot.mk _ (ν (e y)) := Quot.sound (Or.inl rfl)
          exact f3.symm
        · rw [hf]; exact f2 _)
      (by
        intro a b hab
        obtain ⟨x, rfl⟩ := e.surjective a
        rcases hab with rfl | rfl
        · rw [← hn, e.symm_apply_apply, e.symm_apply_apply, f1 x, ← rot_face σ x]
          have f3 : Quot.mk (crel σ Finset.univ) (faceRotation σ x) =
            Quot.mk _ (σ (faceRotation σ x)) := Quot.sound (Or.inl rfl)
          exact f3.symm
        · rw [← hf, e.symm_apply_apply, e.symm_apply_apply]; exact f1 x)
      (fun a => by rw [e.symm_apply_apply]) (fun b => by rw [e.apply_symm_apply])
    constructor
    · intro h x y; apply E.symm.injective
      generalize E.symm (Quot.mk _ x) = a; generalize E.symm (Quot.mk _ y) = b
      induction a using Quot.ind; induction b using Quot.ind; exact h _ _
    · intro h x y; apply E.injective
      generalize E (Quot.mk _ x) = a; generalize E (Quot.mk _ y) = b
      induction a using Quot.ind; induction b using Quot.ind; exact h _ _
  rw [planar_iff, hc, hV, hF]; rfl

theorem Enc.planar {T : Decorated m} {φ ν : Equiv.Perm α} {P : α → Prop} {a : α}
    (E : Enc T φ ν P a) : APlanar φ ν m :=
  (planar_transfer _ _ _ E.e E.flip E.face).1 T.1.property

/-- Every planar data with the right number of darts is realized by labels. -/
theorem realize [Fintype α] (φ ν : Equiv.Perm α) (P : α → Prop) (a : α)
    (hφ : ∀ x, φ (φ x) = x) (hne : ∀ x, φ x ≠ x) (hP : ∀ x, P (φ x) ↔ P x)
    (hc : Fintype.card α = 2 * (m : ℕ)) (hpl : APlanar φ ν m) :
    ∃ T : Decorated m, Nonempty (Enc T φ ν P a) := by
  let e : Dart m ≃ α := P70.involutionDartEquiv φ hφ hne a m hc
  have hf : ∀ x, e (edgeFlip m x) = φ (e x) := P70.involutionDartEquiv_flip φ hφ hne a m hc
  have hr : e (root m) = a := P70.involutionDartEquiv_root φ hφ hne a m hc
  let σ : Rotation m := (e.trans (vrot φ ν)).trans e.symm
  have hn : ∀ x, e (faceRotation σ x) = ν (e x) := by
    intro x
    have h : faceRotation σ x = e.symm (ν (e x)) := by
      rw [face_apply, Equiv.symm_apply_eq]
      apply e.injective
      simp [σ, vrot, hf]
    rw [h, Equiv.apply_symm_apply]
  refine ⟨(⟨σ, (planar_transfer σ φ ν e hf hn).2 hpl⟩,
    Finset.univ.filter fun i => P (e (i, false))), ⟨⟨e, hf, hn, ?_, hr⟩⟩⟩
  rintro ⟨i, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases b
  · rfl
  · have := hf (i, false)
    rw [flip_apply] at this
    simp only [Bool.not_false] at this
    rw [this, hP]

theorem isom_of_equiv {T U : Decorated m} (p : Equiv.Perm (Dart m)) (hr : p (root m) = root m)
    (hf : ∀ x, p (edgeFlip m x) = edgeFlip m (p x))
    (hn : ∀ x, p (faceRotation T.1.val x) = faceRotation U.1.val (p x))
    (hP : ∀ x : Dart m, x.1 ∈ T.2 ↔ (p x).1 ∈ U.2) : Isom T U := by
  refine ⟨p, hr, hf, fun x => ?_, hP⟩
  obtain ⟨y, rfl⟩ := (faceRotation T.1.val).surjective x
  rw [rot_face, hf, hn, rot_face]

theorem Enc.isom {T U : Decorated m} {φ ν : Equiv.Perm α} {P : α → Prop} {a : α}
    (E : Enc T φ ν P a) (E' : Enc U φ ν P a) : Isom T U := by
  have hp : ∀ x, E'.e (E'.e.symm (E.e x)) = E.e x := fun x => E'.e.apply_symm_apply _
  refine isom_of_equiv (E.e.trans E'.e.symm) ?_ ?_ ?_ ?_
  · apply E'.e.injective; exact (hp _).trans (E.root.trans E'.root.symm)
  · intro x; apply E'.e.injective
    refine (hp _).trans ?_
    rw [E.flip, E'.flip]; exact congrArg φ (hp x).symm
  · intro x; apply E'.e.injective
    refine (hp _).trans ?_
    rw [E.face, E'.face]; exact congrArg ν (hp x).symm
  · intro x; rw [E.crossed, E'.crossed]; exact iff_of_eq (congrArg P (hp x).symm)

def Enc.ofIsom {T U : Decorated m} {φ ν : Equiv.Perm α} {P : α → Prop} {a : α}
    (E : Enc U φ ν P a) (p : Equiv.Perm (Dart m)) (hr : p (ST1.root m) = ST1.root m)
    (hf : ∀ d, p (edgeFlip m d) = edgeFlip m (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d))
    (hA : ∀ d : Dart m, d.1 ∈ T.2 ↔ (p d).1 ∈ U.2) : Enc T φ ν P a where
  e := p.trans E.e
  flip x := (congrArg E.e (hf x)).trans (E.flip _)
  face x := by
    have h : p (faceRotation T.1.val x) = faceRotation U.1.val (p x) := by
      apply U.1.val.injective; rw [← hv, rot_face, rot_face, hf]
    exact (congrArg E.e h).trans (E.face _)
  crossed x := (hA x).trans (E.crossed _)
  root := (congrArg E.e hr).trans E.root

theorem enc_representative {T : Decorated m} {φ ν : Equiv.Perm α} {P : α → Prop} {a : α}
    (E : Enc T φ ν P a) : Nonempty (Enc (representative (Quotient.mk (mapSetoid m) T)) φ ν P a) := by
  obtain ⟨p, hr, hf, hv, hA⟩ : Isom (representative (Quotient.mk (mapSetoid m) T)) T :=
    Quotient.exact (Quotient.out_eq (Quotient.mk (mapSetoid m) T))
  exact ⟨E.ofIsom p hr hf hv hA⟩

end
end CriticalFK.P72
