import CriticalFK.P73CycleCounts
import CriticalFK.P70PairLabels

/-! Cycle counts of permutations, orbits of a pair of maps, and the genus
inequality `V + F ≤ E + 2 C` for arbitrary pairs of permutations. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv

/-- Number of cycles, fixed points included. -/
abbrev cyc {α : Type} [Finite α] (f : Perm α) : ℕ := P73.cycleCount f

/-- A predicate which is invariant under both maps. -/
def Inv2 {α : Type} (f g : α → α) (P : α → Prop) : Prop :=
  ∀ x, (P (f x) ↔ P x) ∧ (P (g x) ↔ P x)

/-- Same orbit under the two maps, defined by invariant predicates. -/
def orbS {α : Type} (f g : α → α) : Setoid α where
  r x y := ∀ P, Inv2 f g P → (P x ↔ P y)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h P hP => (h P hP).symm,
    fun h h' P hP => (h P hP).trans (h' P hP)⟩

def Conn {α : Type} (f g : α → α) : Prop := ∀ x y, (orbS f g).r x y

abbrev orb {α : Type} (f g : α → α) : ℕ := Nat.card (Quotient (orbS f g))

variable {α β γ : Type}

theorem orbS_inv (f g : α → α) (v : α → γ) (hf : ∀ x, v (f x) = v x) (hg : ∀ x, v (g x) = v x)
    {x y : α} (h : (orbS f g).r x y) : v x = v y :=
  ((h (fun z => v x = v z) (fun z => by
    change (v x = v (f z) ↔ v x = v z) ∧ (v x = v (g z) ↔ v x = v z)
    rw [hf, hg]; exact ⟨Iff.rfl, Iff.rfl⟩)).mp rfl)

theorem orbS_left (f g : α → α) (x : α) : (orbS f g).r (f x) x := fun _ h => (h x).1
theorem orbS_right (f g : α → α) (x : α) : (orbS f g).r (g x) x := fun _ h => (h x).2

theorem sameCycle_inv [Finite α] (f : Perm α) (v : α → γ) (hv : ∀ x, v (f x) = v x) {x y : α}
    (h : f.SameCycle x y) : v x = v y := P73.cycle_invariant f v hv h

theorem cyc_ge [Finite α] (f : Perm α) (v : α → γ) (hv : ∀ x, v (f x) = v x)
    (hs : Function.Surjective v) : Nat.card γ ≤ cyc f := by
  refine Nat.card_le_card_of_surjective
    (Quot.lift v fun x y h => sameCycle_inv f v hv ((P73.permGraph_reachable_iff _ _ _).mp h) :
      P73.CycleClass f → γ) ?_
  intro c
  obtain ⟨x, rfl⟩ := hs c
  exact ⟨P73.cycleClass f x, rfl⟩

theorem orb_ge [Finite α] (f g : α → α) (v : α → γ) (hf : ∀ x, v (f x) = v x)
    (hg : ∀ x, v (g x) = v x) (hs : Function.Surjective v) : Nat.card γ ≤ orb f g := by
  refine Nat.card_le_card_of_surjective
    (Quotient.lift v fun x y h => orbS_inv f g v hf hg h : Quotient (orbS f g) → γ) ?_
  intro c
  obtain ⟨x, rfl⟩ := hs c
  exact ⟨Quotient.mk _ x, rfl⟩

theorem cycleClass_surj [Finite α] (f : Perm α) : Function.Surjective (P73.cycleClass f) :=
  fun c => Quot.exists_rep c

theorem cyc_inv [Finite α] (f : Perm α) : cyc f⁻¹ = cyc f := by
  apply le_antisymm
  · apply cyc_ge f (P73.cycleClass f⁻¹) _ (cycleClass_surj _)
    intro x
    exact (P73.cycleClass_eq_iff _ _ _).mpr (Perm.SameCycle.inv (Perm.SameCycle.apply_left .rfl))
  · apply cyc_ge f⁻¹ (P73.cycleClass f) _ (cycleClass_surj _)
    intro x
    have h := P73.cycleClass_step f (f⁻¹ x)
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x] at h
    exact h.symm

theorem cyc_conj [Finite α] [Finite β] (f : Perm α) (g : Perm β) (e : α ≃ β)
    (h : ∀ x, e (f x) = g (e x)) : cyc f = cyc g := by
  apply le_antisymm
  · apply cyc_ge g (fun y => P73.cycleClass f (e.symm y))
    · intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      simp only [← h, symm_apply_apply, P73.cycleClass_step]
    · intro c
      obtain ⟨x, rfl⟩ := cycleClass_surj f c
      exact ⟨e x, by simp⟩
  · apply cyc_ge f (fun x => P73.cycleClass g (e x))
    · intro x
      simp only [h, P73.cycleClass_step]
    · intro c
      obtain ⟨x, rfl⟩ := cycleClass_surj g c
      exact ⟨e.symm x, by simp⟩

theorem cyc_one [Finite α] : cyc (1 : Perm α) = Nat.card α := by
  apply le_antisymm
  · exact Nat.card_le_card_of_surjective _ (cycleClass_surj _)
  · exact cyc_ge 1 id (fun _ => rfl) Function.surjective_id

theorem cyc_le [Finite α] (f : Perm α) : cyc f ≤ Nat.card α :=
  Nat.card_le_card_of_surjective _ (cycleClass_surj f)

/-- Genus is nonnegative on every orbit. -/
theorem genus [Finite α] (a f : Perm α) :
    cyc f + cyc a + cyc (a * f⁻¹) ≤ Nat.card α + 2 * orb a f := by
  induction hn : Nat.card α - cyc a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  by_cases h1 : a = 1
  · subst h1
    have h := orb_ge (1 : Perm α) f (P73.cycleClass f) (fun _ => rfl) (P73.cycleClass_step f)
      (cycleClass_surj f)
    change cyc f ≤ _ at h
    rw [one_mul, cyc_inv, cyc_one]
    omega
  obtain ⟨x, hx⟩ : ∃ x, a x ≠ x := by
    by_contra hc
    push Not at hc
    exact h1 (Equiv.ext hc)
  set y := a x with hy
  set b := swap x y * a with hb
  have hab : a = swap x y * b := by rw [hb, ← mul_assoc, swap_mul_self, one_mul]
  have hsc : a.SameCycle x y := Perm.SameCycle.apply_right .rfl
  have hbc : cyc b = cyc a + 1 := P73.cycleCount_swap_split a x y hx.symm hsc
  have hnb : ¬ b.SameCycle x y := P73.swap_splits_cycle a hx.symm hsc
  have hle := cyc_le b
  have hib := ih (Nat.card α - cyc b) (by omega) b rfl
  have hprod : a * f⁻¹ = swap x y * (b * f⁻¹) := by rw [← mul_assoc, ← hab]
  have hstep : ∀ z, a z = b z ∨ (a z = x ∧ b z = y) ∨ (a z = y ∧ b z = x) := by
    intro z
    rw [hab, Perm.mul_apply]
    by_cases h1 : b z = x
    · exact Or.inr (Or.inr ⟨by rw [h1, swap_apply_left], h1⟩)
    by_cases h2 : b z = y
    · exact Or.inr (Or.inl ⟨by rw [h2, swap_apply_right], h2⟩)
    · exact Or.inl (swap_apply_of_ne_of_ne h1 h2)
  by_cases ho : (orbS b f).r x y
  · have h2 : orb b f ≤ orb a f := by
      refine orb_ge a f (Quotient.mk (orbS b f)) ?_ ?_ Quotient.mk_surjective
      · intro z
        apply Quotient.sound
        rcases hstep z with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h]; exact orbS_left b f z
        · rw [h]
          exact (orbS b f).trans ho (h' ▸ orbS_left b f z)
        · rw [h]
          exact (orbS b f).trans ((orbS b f).symm ho) (h' ▸ orbS_left b f z)
      · exact fun z => Quotient.sound (orbS_right b f z)
    have h3 : cyc (a * f⁻¹) ≤ cyc (b * f⁻¹) + 1 := by
      rw [hprod]
      by_cases hs : (b * f⁻¹).SameCycle x y
      · exact (P73.cycleCount_swap_split _ x y hx.symm hs).le
      · have := P73.cycleCount_swap_join _ x y hs
        change cyc _ + 1 = cyc _ at this
        omega
    omega
  · have hs : ¬ (b * f⁻¹).SameCycle x y := by
      intro hs
      apply ho
      have := sameCycle_inv (b * f⁻¹) (Quotient.mk (orbS b f)) (fun z => by
        apply Quotient.sound
        have h2 := orbS_right b f (f⁻¹ z)
        rw [show f (f⁻¹ z) = z from f.apply_symm_apply z] at h2
        exact (orbS b f).trans (orbS_left b f _) ((orbS b f).symm h2)) hs
      exact Quotient.exact this
    have h3 := P73.cycleCount_swap_join _ x y hs
    rw [← hprod] at h3
    change cyc _ + 1 = cyc _ at h3
    have hq : (Quotient.mk (orbS b f) x) ≠ Quotient.mk (orbS b f) y :=
      fun h => ho (Quotient.exact h)
    let v : α → {c : Quotient (orbS b f) // c ≠ Quotient.mk _ y} := fun z =>
      if h : Quotient.mk (orbS b f) z = Quotient.mk _ y then ⟨Quotient.mk _ x, hq⟩
      else ⟨Quotient.mk _ z, h⟩
    have hv : ∀ z z', Quotient.mk (orbS b f) z = Quotient.mk (orbS b f) z' → v z = v z' := by
      intro z z' h
      simp only [v, h]
    have hvxy : v x = v y := by simp [v, hq]
    have h4 : Nat.card {c : Quotient (orbS b f) // c ≠ Quotient.mk _ y} ≤ orb a f := by
      refine orb_ge a f v ?_ ?_ ?_
      · intro z
        have hz : v (b z) = v z := hv _ _ (Quotient.sound (orbS_left b f z))
        rcases hstep z with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h, hz]
        · exact (congrArg v h).trans (hvxy.trans ((congrArg v h').symm.trans hz))
        · exact (congrArg v h).trans (hvxy.symm.trans ((congrArg v h').symm.trans hz))
      · exact fun z => hv _ _ (Quotient.sound (orbS_right b f z))
      · rintro ⟨c, hc⟩
        obtain ⟨z, rfl⟩ := Quotient.exists_rep c
        exact ⟨z, by simp [v, hc]⟩
    let := Fintype.ofFinite (Quotient (orbS b f))
    have h5 : 0 < Fintype.card (Quotient (orbS b f)) := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ x⟩
    have h6 : orb b f = Fintype.card (Quotient (orbS b f)) := Nat.card_eq_fintype_card
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h4
    omega

theorem card_le_two_cyc [Finite α] (a : Perm α) (hi : ∀ x, a (a x) = x) (hne : ∀ x, a x ≠ x) :
    Nat.card α ≤ 2 * cyc a := by
  rcases isEmpty_or_nonempty α with h | ⟨⟨a₀⟩⟩
  · simp
  · have h := cyc_ge a (P70.pairOf a hi) (P70.pairOf_flip a hi) Quotient.mk_surjective
    have h2 := Nat.card_congr (P70.pairProductEquiv a hi hne a₀)
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
    omega

/-- `V + F ≤ E + 2 C`, doubled, for a map with edge involution `a` and face rotation `f`. -/
theorem euler_le [Finite α] (a f : Perm α) (hi : ∀ x, a (a x) = x) (hne : ∀ x, a x ≠ x) :
    2 * (cyc f + cyc (a * f⁻¹)) ≤ Nat.card α + 4 * orb a f := by
  have h1 := genus a f
  have h2 := card_le_two_cyc a hi hne
  omega

theorem orb_le_one [Finite α] (f g : α → α) (h : Conn f g) : orb f g ≤ 1 := by
  have : Subsingleton (Quotient (orbS f g)) := ⟨by
    intro x y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound (h x y)⟩
  exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

theorem cyc_sum [Finite α] [Finite β] (f : Perm α) (g : Perm β) :
    cyc (Equiv.sumCongr f g) = cyc f + cyc g := by
  apply le_antisymm
  · change _ ≤ Nat.card (P73.CycleClass f) + Nat.card (P73.CycleClass g)
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_surjective (Sum.elim
      (Quot.lift (fun x => P73.cycleClass (Equiv.sumCongr f g) (.inl x)) (fun x y h =>
        sameCycle_inv f (fun x => P73.cycleClass (Equiv.sumCongr f g) (.inl x)) (fun x =>
          P73.cycleClass_step (Equiv.sumCongr f g) (.inl x)) ((P73.permGraph_reachable_iff _ _ _).mp h)))
      (Quot.lift (fun x => P73.cycleClass (Equiv.sumCongr f g) (.inr x)) (fun x y h =>
        sameCycle_inv g (fun x => P73.cycleClass (Equiv.sumCongr f g) (.inr x)) (fun x =>
          P73.cycleClass_step (Equiv.sumCongr f g) (.inr x)) ((P73.permGraph_reachable_iff _ _ _).mp h)))
      : P73.CycleClass f ⊕ P73.CycleClass g → P73.CycleClass (Equiv.sumCongr f g)) ?_
    intro c
    obtain ⟨x | x, rfl⟩ := cycleClass_surj _ c
    · exact ⟨.inl (P73.cycleClass f x), rfl⟩
    · exact ⟨.inr (P73.cycleClass g x), rfl⟩
  · change Nat.card (P73.CycleClass f) + Nat.card (P73.CycleClass g) ≤ _
    rw [← Nat.card_sum]
    refine cyc_ge (Equiv.sumCongr f g) (Sum.map (P73.cycleClass f) (P73.cycleClass g)) ?_
      (Function.Surjective.sumMap (cycleClass_surj f) (cycleClass_surj g))
    rintro (x | x)
    · exact congrArg Sum.inl (P73.cycleClass_step f x)
    · exact congrArg Sum.inr (P73.cycleClass_step g x)

#print axioms euler_le
#print axioms cyc_sum
end CriticalFK.P84
