import CriticalFK.P72Insert
import Mathlib.Dynamics.PeriodicPts.Defs

/-! Splitting one cycle of a rotation at two darts `x ≠ y`, and joining the two
halves by a new edge; the new darts are `inr false` (after `x`) and `inr true` (after `y`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P388
open P72

section
variable {D : Type} (σ : Equiv.Perm D) (x y : D)

def spl : Equiv.Perm (D ⊕ Bool) :=
  Equiv.sumCongr σ (Equiv.refl Bool) * (Equiv.swap (Sum.inl x) (Sum.inr false) *
    (Equiv.swap (Sum.inl y) (Sum.inr true) * Equiv.swap (Sum.inr false) (Sum.inr true)))

variable {x y} (hxy : x ≠ y)
include hxy

theorem spl_x : spl σ x y (.inl x) = .inr false := by
  simp [spl, Equiv.swap_apply_of_ne_of_ne, hxy]
omit hxy in
theorem spl_y : spl σ x y (.inl y) = .inr true := by
  simp [spl, Equiv.swap_apply_of_ne_of_ne]
theorem spl_false : spl σ x y (.inr false) = .inl (σ y) := by
  simp [spl, Equiv.swap_apply_of_ne_of_ne, hxy.symm]
omit hxy in
theorem spl_true : spl σ x y (.inr true) = .inl (σ x) := by
  simp [spl, Equiv.swap_apply_of_ne_of_ne]
omit hxy in
theorem spl_ne {a : D} (h : a ≠ x) (h' : a ≠ y) : spl σ x y (.inl a) = .inl (σ a) := by
  simp [spl, Equiv.swap_apply_of_ne_of_ne, h, h']

/-- Contraction of the new edge, compatible with the vertices and with the faces. -/
def back (x y : D) : D ⊕ Bool → D | .inl a => a | .inr false => y | .inr true => x

variable (φ : Equiv.Perm D) (P : D ⊕ Bool → Prop)

/-- Occupied new edge: the clusters are unchanged. -/
def splCluster (h : P (.inr false)) (hq : Quot.mk (gen σ φ (fun a => P (.inl a))) x = Quot.mk _ y) :
    Quot (gen (spl σ x y) (sumFlip φ) P) ≃ Quot (gen σ φ (fun a => P (.inl a))) :=
  have hs : ∀ a, Quot.mk (gen σ φ (fun a => P (.inl a))) a = Quot.mk _ (σ a) :=
    fun a => Quot.sound (Or.inl rfl)
  have hS : ∀ a, Quot.mk (gen (spl σ x y) (sumFlip φ) P) a = Quot.mk _ (spl σ x y a) :=
    fun a => Quot.sound (Or.inl rfl)
  have hE : Quot.mk (gen (spl σ x y) (sumFlip φ) P) (.inr false) = Quot.mk _ (.inr true) :=
    Quot.sound (Or.inr ⟨h, sumFlip_false φ⟩)
  have h1 : Quot.mk (gen (spl σ x y) (sumFlip φ) P) (.inl x) = Quot.mk _ (.inr false) :=
    (hS _).trans (by rw [spl_x σ hxy])
  have h2 : Quot.mk (gen (spl σ x y) (sumFlip φ) P) (.inl y) = Quot.mk _ (.inr true) :=
    (hS _).trans (by rw [spl_y σ])
  quotEquiv (back x y) Sum.inl
    (by
      rintro (a | b) c (rfl | ⟨ha, rfl⟩)
      · by_cases hx : a = x
        · subst hx; rw [spl_x σ hxy]; exact hq
        · by_cases hy : a = y
          · subst hy; rw [spl_y σ]; exact hq.symm
          · rw [spl_ne σ hx hy]; exact hs a
      · exact Quot.sound (Or.inr ⟨ha, rfl⟩)
      · cases b
        · rw [spl_false σ hxy]; exact hs y
        · rw [spl_true σ]; exact hs x
      · cases b
        · rw [sumFlip_false]; exact hq.symm
        · rw [sumFlip_true]; exact hq)
    (by
      rintro a c (rfl | ⟨ha, rfl⟩)
      · by_cases hx : a = x
        · subst hx
          exact h1.trans (hE.trans ((hS _).trans (by rw [spl_true σ])))
        · by_cases hy : a = y
          · subst hy
            exact h2.trans (hE.symm.trans ((hS _).trans (by rw [spl_false σ hxy])))
          · exact (hS _).trans (by rw [spl_ne σ hx hy])
      · exact Quot.sound (Or.inr ⟨ha, rfl⟩))
    (by
      rintro (a | b)
      · rfl
      · cases b
        · exact h2.trans hE.symm
        · exact h1.trans hE)
    (fun _ => rfl)

theorem splFace_false : (spl σ x y).symm (sumFlip φ (.inr false)) = .inl y := by
  rw [Equiv.symm_apply_eq, spl_y σ, sumFlip_false]
theorem splFace_true : (spl σ x y).symm (sumFlip φ (.inr true)) = .inl x := by
  rw [Equiv.symm_apply_eq, spl_x σ hxy, sumFlip_true]
omit hxy in
theorem splFace_x {a : D} (h : φ a = σ x) :
    (spl σ x y).symm (sumFlip φ (.inl a)) = .inr true := by
  rw [Equiv.symm_apply_eq, spl_true σ, sumFlip_inl, h]
theorem splFace_y {a : D} (h : φ a = σ y) :
    (spl σ x y).symm (sumFlip φ (.inl a)) = .inr false := by
  rw [Equiv.symm_apply_eq, spl_false σ hxy, sumFlip_inl, h]
omit hxy in
theorem splFace_ne {a : D} (h : φ a ≠ σ x) (h' : φ a ≠ σ y) :
    (spl σ x y).symm (sumFlip φ (.inl a)) = .inl (σ.symm (φ a)) := by
  rw [Equiv.symm_apply_eq, spl_ne σ, Equiv.apply_symm_apply, sumFlip_inl]
  · intro e; exact h (by rw [← e, Equiv.apply_symm_apply])
  · intro e; exact h' (by rw [← e, Equiv.apply_symm_apply])

/-- Vacant new dual edge: the faces and the dual clusters are unchanged. -/
def splFaces (h : ¬ P (.inr false)) (h' : ¬ P (.inr true)) :
    Quot (gen ((sumFlip φ).trans (spl σ x y).symm) (sumFlip φ) P) ≃
      Quot (gen (φ.trans σ.symm) φ (fun a => P (.inl a))) :=
  have hS : ∀ a, Quot.mk (gen ((sumFlip φ).trans (spl σ x y).symm) (sumFlip φ) P) a =
      Quot.mk _ ((spl σ x y).symm (sumFlip φ a)) := fun a => Quot.sound (Or.inl rfl)
  have h1 := (hS (.inr false)).trans (by rw [splFace_false σ hxy])
  have h2 := (hS (.inr true)).trans (by rw [splFace_true σ hxy])
  have hs : ∀ a, Quot.mk (gen (φ.trans σ.symm) φ (fun a => P (.inl a))) a =
      Quot.mk _ (σ.symm (φ a)) := fun a => Quot.sound (Or.inl rfl)
  quotEquiv (back x y) Sum.inl
    (by
      rintro (a | b) c (rfl | ⟨ha, rfl⟩)
      · change _ = Quot.mk _ (back x y ((spl σ x y).symm (sumFlip φ (.inl a))))
        by_cases hx : φ a = σ x
        · rw [splFace_x σ φ hx]
          exact (hs a).trans (by rw [hx, Equiv.symm_apply_apply]; rfl)
        · by_cases hy : φ a = σ y
          · rw [splFace_y σ hxy φ hy]
            exact (hs a).trans (by rw [hy, Equiv.symm_apply_apply]; rfl)
          · rw [splFace_ne σ φ hx hy]; exact hs a
      · exact Quot.sound (Or.inr ⟨ha, rfl⟩)
      · change _ = Quot.mk _ (back x y ((spl σ x y).symm (sumFlip φ (.inr b))))
        cases b
        · rw [splFace_false σ hxy]; rfl
        · rw [splFace_true σ hxy]; rfl
      · cases b
        · exact absurd ha h
        · exact absurd ha h')
    (by
      rintro a c (rfl | ⟨ha, rfl⟩)
      · change _ = Quot.mk _ (Sum.inl (σ.symm (φ a)))
        by_cases hx : φ a = σ x
        · refine (hS _).trans ?_
          rw [splFace_x σ φ hx, hx, Equiv.symm_apply_apply]; exact h2
        · by_cases hy : φ a = σ y
          · refine (hS _).trans ?_
            rw [splFace_y σ hxy φ hy, hy, Equiv.symm_apply_apply]; exact h1
          · refine (hS _).trans ?_
            rw [splFace_ne σ φ hx hy]
      · exact Quot.sound (Or.inr ⟨ha, rfl⟩))
    (by
      rintro (a | b)
      · rfl
      · cases b
        · exact h1.symm
        · exact h2.symm)
    (fun _ => rfl)

/-- No open edge: one more vertex. `S` is the part of the cycle cut off by the split. -/
def splVertex (hP : ∀ a, ¬ P a) (S : D → Prop) (hx : S x) (hx' : ¬ S (σ x)) (hy : ¬ S y)
    (hy' : S (σ y)) (hS : ∀ a, a ≠ x → a ≠ y → (S a ↔ S (σ a)))
    (hc : ∀ a, S a → Quot.mk (gen (spl σ x y) (sumFlip φ) P) (.inr false) = Quot.mk _ (.inl a))
    (hd : ∀ a, S a → Quot.mk (gen σ φ (fun a => P (.inl a))) y = Quot.mk _ a) :
    Quot (gen (spl σ x y) (sumFlip φ) P) ≃ Option (Quot (gen σ φ (fun a => P (.inl a)))) :=
  have hs : ∀ a, Quot.mk (gen σ φ (fun a => P (.inl a))) a = Quot.mk _ (σ a) :=
    fun a => Quot.sound (Or.inl rfl)
  have hR : ∀ a, Quot.mk (gen (spl σ x y) (sumFlip φ) P) a = Quot.mk _ (spl σ x y a) :=
    fun a => Quot.sound (Or.inl rfl)
  have h2 : Quot.mk (gen (spl σ x y) (sumFlip φ) P) (.inl y) = Quot.mk _ (.inr true) :=
    (hR _).trans (by rw [spl_y σ])
  quotOptionEquiv
    (fun a => match a with
      | .inl a => if S a then none else some a
      | .inr false => none
      | .inr true => some y)
    (fun b => if S b then .inl y else .inl b) (.inr false)
    (by
      rintro (a | b) c (rfl | ⟨ha, rfl⟩)
      · by_cases h : a = x
        · subst h; rw [spl_x σ hxy]; simp [hx]
        · by_cases h' : a = y
          · subst h'; rw [spl_y σ]; simp [hy]
          · rw [spl_ne σ h h']
            by_cases h3 : S a
            · simp [h3, (hS a h h').1 h3]
            · have h4 : ¬ S (σ a) := fun h4 => h3 ((hS a h h').2 h4)
              simp only [h3, h4, ite_false, Option.map_some]
              exact congrArg some (hs a)
      · exact absurd ha (hP _)
      · cases b
        · rw [spl_false σ hxy]; simp [hy']
        · rw [spl_true σ]
          simp only [hx', ite_false, Option.map_some]
          exact congrArg some ((hd x hx).trans (hs x))
      · exact absurd ha (hP _))
    (by
      rintro a c (rfl | ⟨ha, rfl⟩)
      · by_cases h : a = x
        · subst h
          simp only [hx, hx', ite_true, ite_false]
          exact h2.trans ((hR _).trans (by rw [spl_true σ]))
        · by_cases h' : a = y
          · subst h'; simp only [hy, hy', ite_true, ite_false]
          · by_cases h3 : S a
            · simp only [h3, (hS a h h').1 h3, ite_true]
            · have h4 : ¬ S (σ a) := fun h4 => h3 ((hS a h h').2 h4)
              simp only [h3, h4, ite_false]
              exact (hR _).trans (by rw [spl_ne σ h h'])
      · exact absurd ha (hP _))
    rfl
    (by
      rintro (a | b)
      · by_cases h : S a
        · simp only [h, ite_true]; exact hc a h
        · simp only [h, ite_false]
      · cases b
        · rfl
        · simp only [hy, ite_false]; exact h2)
    (by
      intro b
      by_cases h : S b
      · simp only [h, hy, ite_true, ite_false, Option.map_some]; exact congrArg some (hd b h)
      · simp only [h, ite_false, Option.map_some])
end
end CriticalFK.P388
