import CriticalFK.S44DefsNest

/-! A numbering without gaps is fixed by an order preserving matching. -/

set_option autoImplicit false
noncomputable section
open Set

namespace CriticalFK.P469

theorem numbered_equiv_eq {A B : Set ℕ}
    (hA : ∀ k ∈ A, ∀ j < k, j ∈ A)
    (hB : ∀ k ∈ B, ∀ j < k, j ∈ B)
    (e : A ≃ B)
    (he : ∀ i j : A, (e i).val < (e j).val ↔ i.val < j.val) :
    ∀ i : A, (e i).val = i.val := by
  have H : ∀ k, ∀ hk : k ∈ A, (e ⟨k, hk⟩).val = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      apply le_antisymm
      · by_contra hle
        have hlt : k < (e ⟨k, hk⟩).val := lt_of_not_ge hle
        have hb : k ∈ B := hB _ (e ⟨k, hk⟩).property k hlt
        let j := e.symm ⟨k, hb⟩
        have hj : j.val < k := (he j ⟨k, hk⟩).1 (by simpa [j] using hlt)
        have hi := ih j.val hj j.property
        have hji : j.val = k := by simpa [j] using hi.symm
        omega
      · by_contra hge
        have hlt : (e ⟨k, hk⟩).val < k := lt_of_not_ge hge
        have ha : (e ⟨k, hk⟩).val ∈ A := hA k hk _ hlt
        have hi := ih _ hlt ha
        have hij : e ⟨(e ⟨k, hk⟩).val, ha⟩ = e ⟨k, hk⟩ := Subtype.ext hi
        have hji := congrArg Subtype.val (e.injective hij)
        exact (ne_of_lt hlt) hji
  intro i
  exact H i.val i.property

theorem numbered_lt_iff {α : Type*} [LinearOrder α]
    {A : Set ℕ} {f : ℕ → α}
    (h : ∀ k ∈ A, ∀ j < k, j ∈ A ∧ f k < f j) :
    ∀ i j, i ∈ A → j ∈ A → (f j < f i ↔ i < j) := by
  intro i j hi hj
  constructor
  · intro hij
    rcases lt_trichotomy i j with hl | he | hl
    · exact hl
    · subst j; exact (lt_irrefl _ hij).elim
    · exact (lt_asymm hij (h i hi j hl).2).elim
  · intro hij
    exact (h j hj i hij).2

end CriticalFK.P469

#print axioms CriticalFK.P469.numbered_equiv_eq
