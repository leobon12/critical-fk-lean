import CriticalFK.P72Quot
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Perm.Finite

/-! Insertion of one leaf edge in a corner of a map, on the darts `D ⊕ Bool`.
`inr false` is the new dart at the old vertex, `inr true` the new leaf. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P72
open ST1

section
variable {D : Type} (σ : Equiv.Perm D) (d : D)

def insPerm : Equiv.Perm (D ⊕ Bool) :=
  Equiv.sumCongr σ (Equiv.refl Bool) * Equiv.swap (Sum.inl d) (Sum.inr false)

theorem insPerm_self : insPerm σ d (.inl d) = .inr false := by simp [insPerm]
theorem insPerm_low : insPerm σ d (.inr false) = .inl (σ d) := by simp [insPerm]
theorem insPerm_leaf : insPerm σ d (.inr true) = .inr true := by
  simp [insPerm, Equiv.swap_apply_of_ne_of_ne]
theorem insPerm_ne {x : D} (h : x ≠ d) : insPerm σ d (.inl x) = .inl (σ x) := by
  simp [insPerm, Equiv.swap_apply_of_ne_of_ne, h]

def sumFlip (φ : Equiv.Perm D) : Equiv.Perm (D ⊕ Bool) :=
  Equiv.sumCongr φ (Equiv.swap false true)
@[simp] theorem sumFlip_inl (φ : Equiv.Perm D) (x : D) : sumFlip φ (.inl x) = .inl (φ x) := rfl
@[simp] theorem sumFlip_false (φ : Equiv.Perm D) : sumFlip φ (.inr false) = .inr true := by
  simp [sumFlip]
@[simp] theorem sumFlip_true (φ : Equiv.Perm D) : sumFlip φ (.inr true) = .inr false := by
  simp [sumFlip]

/-- Contraction of the new edge. -/
def retr : D ⊕ Bool → D | .inl x => x | .inr _ => d

/-- Cluster relation in terms of a rotation, an edge involution and open darts. -/
abbrev gen {E : Type} (s f : Equiv.Perm E) (P : E → Prop) : E → E → Prop :=
  fun x y => s x = y ∨ (P x ∧ f x = y)

variable (φ : Equiv.Perm D) (P : D ⊕ Bool → Prop)

theorem ins_inl_path (r : D ⊕ Bool → D ⊕ Bool → Prop)
    (hr : ∀ x, r x (insPerm σ d x)) (x : D) :
    Quot.mk r (.inl x) = Quot.mk r (.inl (σ x)) := by
  by_cases h : x = d
  · subst h
    have h1 := Quot.sound (hr (.inl x))
    have h2 := Quot.sound (hr (.inr false))
    rw [insPerm_self] at h1; rw [insPerm_low] at h2
    exact h1.trans h2
  · have h1 := Quot.sound (hr (.inl x))
    rwa [insPerm_ne σ d h] at h1

/-- Occupied new edge: the clusters are unchanged. -/
def insClusterOcc (h : P (.inr false)) :
    Quot (gen (insPerm σ d) (sumFlip φ) P) ≃ Quot (gen σ φ (fun x => P (.inl x))) :=
  quotEquiv (retr d) Sum.inl
    (by
      rintro (x | b) y (rfl | ⟨hx, rfl⟩)
      · by_cases hx : x = d
        · subst hx; rw [insPerm_self]; rfl
        · rw [insPerm_ne σ d hx]; exact Quot.sound (Or.inl rfl)
      · exact Quot.sound (Or.inr ⟨hx, rfl⟩)
      · cases b
        · rw [insPerm_low]; exact Quot.sound (Or.inl rfl)
        · rw [insPerm_leaf]
      · cases b <;> simp [retr])
    (by
      rintro x y (rfl | ⟨hx, rfl⟩)
      · exact ins_inl_path σ d _ (fun _ => Or.inl rfl) x
      · exact Quot.sound (Or.inr ⟨hx, rfl⟩))
    (by
      have h0 : Quot.mk (gen (insPerm σ d) (sumFlip φ) P) (.inl d) = Quot.mk _ (.inr false) :=
        Quot.sound (Or.inl (insPerm_self σ d))
      rintro (x | b)
      · rfl
      · cases b
        · exact h0
        · exact h0.trans (Quot.sound (Or.inr ⟨h, sumFlip_false φ⟩)))
    (fun _ => rfl)

/-- Vacant new edge: the leaf is one more cluster. -/
def insClusterVac (h : ¬ P (.inr false)) (h' : ¬ P (.inr true)) :
    Quot (gen (insPerm σ d) (sumFlip φ) P) ≃ Option (Quot (gen σ φ (fun x => P (.inl x)))) :=
  quotOptionEquiv
    (fun x => match x with | .inl x => some x | .inr false => some d | .inr true => none)
    Sum.inl (.inr true)
    (by
      rintro (x | b) y (rfl | ⟨hx, rfl⟩)
      · by_cases hx : x = d
        · subst hx; rw [insPerm_self]
        · rw [insPerm_ne σ d hx]; exact congrArg some (Quot.sound (Or.inl rfl))
      · exact congrArg some (Quot.sound (Or.inr ⟨hx, rfl⟩))
      · cases b
        · rw [insPerm_low]; exact congrArg some (Quot.sound (Or.inl rfl))
        · rw [insPerm_leaf]
      · cases b
        · exact absurd hx h
        · exact absurd hx h')
    (by
      rintro x y (rfl | ⟨hx, rfl⟩)
      · exact ins_inl_path σ d _ (fun _ => Or.inl rfl) x
      · exact Quot.sound (Or.inr ⟨hx, rfl⟩))
    rfl
    (by
      rintro (x | b)
      · rfl
      · cases b
        · exact Quot.sound (Or.inl (insPerm_self σ d))
        · rfl)
    (fun _ => rfl)

/-- The face rotation of a map is `s⁻¹ f`. -/
theorem insFace_low : (insPerm σ d).symm (sumFlip φ (.inr false)) = .inr true := by
  rw [Equiv.symm_apply_eq, insPerm_leaf, sumFlip_false]
theorem insFace_leaf : (insPerm σ d).symm (sumFlip φ (.inr true)) = .inl d := by
  rw [Equiv.symm_apply_eq, insPerm_self, sumFlip_true]
theorem insFace_corner (x : D) (h : φ x = σ d) :
    (insPerm σ d).symm (sumFlip φ (.inl x)) = .inr false := by
  rw [Equiv.symm_apply_eq, insPerm_low, sumFlip_inl, h]
theorem insFace_ne (x : D) (h : φ x ≠ σ d) :
    (insPerm σ d).symm (sumFlip φ (.inl x)) = .inl (σ.symm (φ x)) := by
  rw [Equiv.symm_apply_eq, insPerm_ne, Equiv.apply_symm_apply, sumFlip_inl]
  intro h'; exact h (by rw [← h', Equiv.apply_symm_apply])

/-- The leaf is inserted in the interior of one face. -/
def insFace :
    Quot (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) ≃
      Quot (gen (φ.trans σ.symm) φ (fun x => P (.inl x))) :=
  quotEquiv (retr d) Sum.inl
    (by
      rintro (x | b) y (rfl | ⟨hx, rfl⟩)
      · change _ = Quot.mk _ (retr d ((insPerm σ d).symm (sumFlip φ (.inl x))))
        by_cases hx : φ x = σ d
        · rw [insFace_corner σ d φ x hx]
          exact Quot.sound (Or.inl (by simp [hx, retr]))
        · rw [insFace_ne σ d φ x hx]; exact Quot.sound (Or.inl rfl)
      · exact Quot.sound (Or.inr ⟨hx, rfl⟩)
      · change _ = Quot.mk _ (retr d ((insPerm σ d).symm (sumFlip φ (.inr b))))
        cases b
        · rw [insFace_low]; rfl
        · rw [insFace_leaf]; rfl
      · cases b <;> simp [retr])
    (by
      have h1 : Quot.mk (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) (.inr false) =
          Quot.mk _ (.inr true) := Quot.sound (Or.inl (insFace_low σ d φ))
      have h2 : Quot.mk (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) (.inr true) =
          Quot.mk _ (.inl d) := Quot.sound (Or.inl (insFace_leaf σ d φ))
      rintro x y (rfl | ⟨hx, rfl⟩)
      · by_cases hx : φ x = σ d
        · have h0 : Quot.mk (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) (.inl x) =
              Quot.mk _ (.inr false) := Quot.sound (Or.inl (insFace_corner σ d φ x hx))
          refine h0.trans (h1.trans (h2.trans ?_))
          change _ = Quot.mk _ (Sum.inl (σ.symm (φ x)))
          rw [hx, Equiv.symm_apply_apply]
        · exact Quot.sound (Or.inl (insFace_ne σ d φ x hx))
      · exact Quot.sound (Or.inr ⟨hx, rfl⟩))
    (by
      have h1 : Quot.mk (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) (.inr false) =
          Quot.mk _ (.inr true) := Quot.sound (Or.inl (insFace_low σ d φ))
      have h2 : Quot.mk (gen ((sumFlip φ).trans (insPerm σ d).symm) (sumFlip φ) P) (.inr true) =
          Quot.mk _ (.inl d) := Quot.sound (Or.inl (insFace_leaf σ d φ))
      rintro (x | b)
      · rfl
      · cases b
        · exact (h1.trans h2).symm
        · exact h2.symm)
    (fun _ => rfl)

theorem insPerm_injective {σ τ : Equiv.Perm D} {d d' : D}
    (h : insPerm σ d = insPerm τ d') : σ = τ ∧ d = d' := by
  have hd : d = d' := by
    have h1 := insPerm_self σ d
    rw [h] at h1
    by_contra hne
    rw [insPerm_ne τ d' hne] at h1; cases h1
  subst hd
  refine ⟨?_, rfl⟩
  have h1 := mul_right_cancel h
  ext x
  have := Equiv.congr_fun h1 (.inl x)
  simpa using this

theorem insPerm_surjective [Finite D] (τ : Equiv.Perm (D ⊕ Bool)) (h : τ (.inr true) = .inr true)
    (h' : τ (.inr false) ≠ .inr false) : ∃ (σ : Equiv.Perm D) (d : D), τ = insPerm σ d := by
  obtain ⟨d, hd⟩ : ∃ d, τ.symm (.inr false) = .inl d := by
    cases hs : τ.symm (.inr false) with
    | inl d => exact ⟨d, rfl⟩
    | inr b =>
      exfalso
      rw [Equiv.symm_apply_eq] at hs
      cases b
      · exact h' hs.symm
      · rw [h] at hs; simp at hs
  have hd' : τ (.inl d) = .inr false := by rw [← hd, Equiv.apply_symm_apply]
  let ρ := τ * Equiv.swap (Sum.inl d) (Sum.inr false)
  have h0 : ρ (.inr false) = .inr false := by simp [ρ, hd']
  have h1 : ρ (.inr true) = .inr true := by
    simp [ρ, h, Equiv.swap_apply_of_ne_of_ne]
  have hm : Set.MapsTo ρ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨x, rfl⟩
    cases hx : ρ (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr b =>
      cases b
      · have := ρ.injective (hx.trans h0.symm); cases this
      · have := ρ.injective (hx.trans h1.symm); cases this
  obtain ⟨⟨σ, β⟩, hσ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
  refine ⟨σ, d, ?_⟩
  have hβ : β = Equiv.refl Bool := by
    ext b
    have h2 := Equiv.congr_fun hσ (.inr b)
    simp only [Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_apply, Sum.map_inr] at h2
    cases b
    · rw [h0] at h2; exact Sum.inr.inj h2
    · rw [h1] at h2; exact Sum.inr.inj h2
  subst hβ
  have h3 : τ = ρ * Equiv.swap (Sum.inl d) (Sum.inr false) := by
    simp [ρ, mul_assoc]
  rw [h3, ← hσ]; rfl
end
end CriticalFK.P72
