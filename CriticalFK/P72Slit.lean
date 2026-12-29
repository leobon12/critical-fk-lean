import CriticalFK.P72Encode

/-! Slitting an edge `{g, φ g}` on abstract dart data. The two new darts are
the sides of the new face of degree two. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72

section
variable {D : Type} (φ ν : Equiv.Perm D) (g : D)

def slitNext : Equiv.Perm (D ⊕ Bool) := Equiv.sumCongr ν (Equiv.swap false true)
@[simp] theorem slitNext_inl (x : D) : slitNext ν (.inl x) = .inl (ν x) := rfl
@[simp] theorem slitNext_false : slitNext ν (.inr false) = .inr true := by simp [slitNext]
@[simp] theorem slitNext_true : slitNext ν (.inr true) = .inr false := by simp [slitNext]

def slitFlip : Equiv.Perm (D ⊕ Bool) :=
  Equiv.swap (Sum.inl (φ g)) (Sum.inr false) * Equiv.swap (Sum.inl g) (Sum.inr true) *
    Equiv.sumCongr φ (Equiv.swap false true)

/-- The slit edge is a genuine edge. -/
structure Proper : Prop where
  inv : ∀ x, φ (φ x) = x
  ne : ∀ x, φ x ≠ x

variable {φ g} (h : Proper φ)
include h

theorem slitFlip_false : slitFlip φ g (.inr false) = .inl g := by
  have h1 : (Sum.inl g : D ⊕ Bool) ≠ Sum.inl (φ g) := fun e => h.ne g (Sum.inl.inj e).symm
  simp [slitFlip, Equiv.swap_apply_of_ne_of_ne h1 Sum.inl_ne_inr]
omit h in
theorem slitFlip_true : slitFlip φ g (.inr true) = .inl (φ g) := by
  simp [slitFlip, Equiv.swap_apply_of_ne_of_ne]
theorem slitFlip_self : slitFlip φ g (.inl g) = .inr false := by
  have h1 : (Sum.inl (φ g) : D ⊕ Bool) ≠ Sum.inl g := fun e => h.ne g (Sum.inl.inj e)
  simp [slitFlip, Equiv.swap_apply_of_ne_of_ne h1 Sum.inl_ne_inr]
theorem slitFlip_other : slitFlip φ g (.inl (φ g)) = .inr true := by
  simp [slitFlip, h.inv, Equiv.swap_apply_of_ne_of_ne]
omit h in
theorem slitFlip_ne (hi : ∀ x, φ (φ x) = x) {x : D} (h1 : x ≠ g) (h2 : x ≠ φ g) :
    slitFlip φ g (.inl x) = .inl (φ x) := by
  have h3 : (Sum.inl (φ x) : D ⊕ Bool) ≠ Sum.inl g := fun e => h2 (by
    rw [← Sum.inl.inj e, hi])
  have h4 : (Sum.inl (φ x) : D ⊕ Bool) ≠ Sum.inl (φ g) := fun e =>
    h1 (φ.injective (Sum.inl.inj e))
  simp only [slitFlip, Equiv.Perm.mul_apply, Equiv.sumCongr_apply, Sum.map_inl]
  rw [Equiv.swap_apply_of_ne_of_ne h3 Sum.inl_ne_inr,
    Equiv.swap_apply_of_ne_of_ne h4 Sum.inl_ne_inr]

/-- Case principle for the old darts. -/
theorem slit_cases (x : D) : x = g ∨ x = φ g ∨ slitFlip φ g (.inl x) = .inl (φ x) := by
  by_cases h1 : x = g
  · exact Or.inl h1
  · by_cases h2 : x = φ g
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (slitFlip_ne h.inv h1 h2))

theorem slitFlip_proper : Proper (slitFlip φ g) := by
  constructor
  · rintro (x | b)
    · by_cases h1 : x = g
      · subst h1; rw [slitFlip_self h, slitFlip_false h]
      · by_cases h2 : x = φ g
        · subst h2; rw [slitFlip_other h, slitFlip_true]
        · rw [slitFlip_ne h.inv h1 h2, slitFlip_ne h.inv, h.inv]
          · intro e; exact h2 (by rw [← e, h.inv])
          · intro e; exact h1 (φ.injective e)
    · cases b
      · rw [slitFlip_false h, slitFlip_self h]
      · rw [slitFlip_true, slitFlip_other h]
  · rintro (x | b)
    · rcases slit_cases (g := g) h x with rfl | rfl | h1
      · rw [slitFlip_self h]; simp
      · rw [slitFlip_other h]; simp
      · rw [h1]; intro e; exact h.ne x (Sum.inl.inj e)
    · cases b
      · rw [slitFlip_false h]; simp
      · rw [slitFlip_true]; simp

omit h in
theorem vrot_step {E : Type} (φ ν : Equiv.Perm E) (a b : E) :
    step (vrot φ ν) a b ↔ ∃ y, ν y = a ∧ φ y = b := by
  constructor
  · intro h; exact ⟨ν.symm a, ν.apply_symm_apply a, h⟩
  · rintro ⟨y, rfl, rfl⟩; exact congrArg φ (ν.symm_apply_apply y)

omit h in
theorem vrot_class {E : Type} (φ ν : Equiv.Perm E) (y : E) :
    Quot.mk (step (vrot φ ν)) (ν y) = Quot.mk _ (φ y) :=
  Quot.sound ((vrot_step φ ν _ _).2 ⟨y, rfl, rfl⟩)

/-- Collapse of the slit. -/
def collapse (φ : Equiv.Perm D) (g : D) : D ⊕ Bool → D
  | .inl x => x | .inr false => φ g | .inr true => g

def slitVertices : Quot (step (vrot (slitFlip φ g) (slitNext ν))) ≃ Quot (step (vrot φ ν)) := by
  have c := vrot_class (slitFlip φ g) (slitNext ν)
  have c1 := c (.inr true)
  have c2 := c (.inr false)
  have c3 := c (.inl g)
  have c4 := c (.inl (φ g))
  rw [slitNext_true, slitFlip_true] at c1
  rw [slitNext_false, slitFlip_false h] at c2
  rw [slitNext_inl, slitFlip_self h] at c3
  rw [slitNext_inl, slitFlip_other h] at c4
  refine quotEquiv (collapse φ g) Sum.inl ?_ ?_ ?_ (fun _ => rfl)
  · intro a b hab
    obtain ⟨y, rfl, rfl⟩ := (vrot_step _ _ a b).1 hab
    have d := vrot_class φ ν
    rcases y with x | b
    · rw [slitNext_inl]
      change Quot.mk _ (ν x) = _
      rcases slit_cases (g := g) h x with rfl | rfl | h1
      · rw [slitFlip_self h]; exact d x
      · rw [slitFlip_other h]; refine (d _).trans ?_; rw [h.inv]; rfl
      · rw [h1]; exact d x
    · cases b
      · rw [slitNext_false, slitFlip_false h]; rfl
      · rw [slitNext_true, slitFlip_true]; rfl
  · intro a b hab
    obtain ⟨x, rfl, rfl⟩ := (vrot_step _ _ a b).1 hab
    rcases slit_cases (g := g) h x with rfl | rfl | h1
    · exact c3.trans c1
    · rw [h.inv]; exact c4.trans c2
    · have := c (.inl x); rwa [h1, slitNext_inl] at this
  · rintro (x | b)
    · rfl
    · cases b
      · exact c1.symm
      · exact c2.symm

def slitConn : Quot (conn (slitFlip φ g) (slitNext ν)) ≃ Quot (conn φ ν) := by
  have cn : ∀ y, Quot.mk (conn (slitFlip φ g) (slitNext ν)) y = Quot.mk _ (slitNext ν y) :=
    fun y => Quot.sound (Or.inl rfl)
  have cf : ∀ y, Quot.mk (conn (slitFlip φ g) (slitNext ν)) y = Quot.mk _ (slitFlip φ g y) :=
    fun y => Quot.sound (Or.inr rfl)
  have dn : ∀ y, Quot.mk (conn φ ν) y = Quot.mk _ (ν y) := fun y => Quot.sound (Or.inl rfl)
  have df : ∀ y, Quot.mk (conn φ ν) y = Quot.mk _ (φ y) := fun y => Quot.sound (Or.inr rfl)
  have c1 := cf (.inr false)
  have c2 := cn (.inr false)
  have c3 := cf (.inr true)
  rw [slitFlip_false h] at c1
  rw [slitNext_false] at c2
  rw [slitFlip_true] at c3
  have c4 := (c1.symm.trans c2).trans c3
  refine quotEquiv (collapse φ g) Sum.inl ?_ ?_ ?_ (fun _ => rfl)
  · rintro (x | b) y (rfl | rfl)
    · exact dn x
    · rcases slit_cases (g := g) h x with rfl | rfl | h1
      · rw [slitFlip_self h]; exact df x
      · rw [slitFlip_other h]; exact (df g).symm
      · rw [h1]; exact df x
    · cases b
      · rw [slitNext_false]; exact (df g).symm
      · rw [slitNext_true]; exact df g
    · cases b
      · rw [slitFlip_false h]; exact (df g).symm
      · rw [slitFlip_true]; exact df g
  · rintro x y (rfl | rfl)
    · exact cn (.inl x)
    · rcases slit_cases (g := g) h x with rfl | rfl | h1
      · exact c4
      · rw [h.inv]; exact c4.symm
      · have := cf (.inl x); rwa [h1] at this
  · rintro (x | b)
    · rfl
    · cases b
      · exact (c2.trans c3).symm
      · exact (c2.symm.trans c1).symm

omit h in
def slitFaces : Quot (step (slitNext ν)) ≃ Option (Quot (step ν)) :=
  quotOptionEquiv (fun x => match x with | .inl x => some x | .inr _ => none) Sum.inl (.inr false)
    (by
      rintro (x | b) y rfl
      · exact congrArg some (Quot.sound rfl)
      · cases b
        · rw [slitNext_false]
        · rw [slitNext_true])
    (by rintro x y rfl; exact Quot.sound rfl)
    rfl
    (by
      rintro (x | b)
      · rfl
      · cases b
        · rfl
        · have q : Quot.mk (step (slitNext ν)) (.inr true) = Quot.mk _ (.inr false) :=
            Quot.sound (slitNext_true ν)
          exact q.symm)
    (fun _ => rfl)

omit h in
theorem slit_face_inl (x y : D) : Quot.mk (step (slitNext ν)) (.inl x) = Quot.mk _ (.inl y) ↔
    Quot.mk (step ν) x = Quot.mk _ y := by
  rw [← (slitFaces ν).injective.eq_iff]
  exact Option.some_inj
omit h in
theorem slit_face_inr (b : Bool) (y : D) :
    Quot.mk (step (slitNext ν)) (.inr b) ≠ Quot.mk _ (.inl y) := by
  intro e
  have := congrArg (slitFaces ν) e
  change none = some _ at this; cases this
omit h in
theorem slit_face_root (b b' : Bool) :
    Quot.mk (step (slitNext ν)) (.inr b) = Quot.mk _ (.inr b') := by
  apply (slitFaces ν).injective; rfl

omit h in
theorem slit_face_count [Finite D] :
    Nat.card (Quot (step (slitNext ν))) = Nat.card (Quot (step ν)) + 1 := by
  rw [Nat.card_congr (slitFaces ν)]
  have : Fintype (Quot (step ν)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

theorem slit_planar [Finite D] (N : ℕ) :
    APlanar (slitFlip φ g) (slitNext ν) (N+1) ↔ APlanar φ ν N := by
  unfold APlanar
  rw [Nat.card_congr (slitVertices ν h), slit_face_count]
  refine and_congr ?_ (by omega)
  let E := slitConn (g := g) ν h
  constructor
  · intro hc x y; apply E.symm.injective
    generalize E.symm (Quot.mk _ x) = a; generalize E.symm (Quot.mk _ y) = b
    induction a using Quot.ind; induction b using Quot.ind; exact hc _ _
  · intro hc x y; apply E.injective
    generalize E (Quot.mk _ x) = a; generalize E (Quot.mk _ y) = b
    induction a using Quot.ind; induction b using Quot.ind; exact hc _ _
end
end CriticalFK.P72
