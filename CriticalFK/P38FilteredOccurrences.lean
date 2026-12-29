import CriticalFK.P38LocalCollection

/-! Filtering a collection filters occurrences without identifying copies. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace CriticalFK.P38
open ST3

def filterOccurrenceEquiv (A : Set Loop) (Γ : LoopCollection) :
    {i : Occurrence Γ // occurrenceLoop i ∈ A} ≃ Occurrence (filterCollection A Γ) where
  toFun i := ⟨i.val.val, by
    change i.val.val.2 < if i.val.val.1.val ∈ A then Γ.multiplicity i.val.val.1 else 0
    have hm : i.val.val.1.val ∈ A := i.property
    rw [if_pos hm]
    exact i.val.property⟩
  invFun i := by
    have hm : i.val.1.val ∈ A := by
      by_contra hn
      have hh := i.property
      change i.val.2 < if i.val.1.val ∈ A then Γ.multiplicity i.val.1 else 0 at hh
      rw [if_neg hn] at hh
      exact Nat.not_lt_zero _ hh
    exact ⟨⟨i.val, by
      have hh := i.property
      change i.val.2 < if i.val.1.val ∈ A then Γ.multiplicity i.val.1 else 0 at hh
      rwa [if_pos hm] at hh⟩, hm⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem filterOccurrenceEquiv_loop (A : Set Loop) (Γ : LoopCollection)
    (i : {i : Occurrence Γ // occurrenceLoop i ∈ A}) :
    occurrenceLoop (filterOccurrenceEquiv A Γ i) = occurrenceLoop i.val := rfl

theorem filterCollection_simpleDisjoint {Γ : LoopCollection} (hΓ : Γ.IsSimpleDisjoint)
    (A : Set Loop) : (filterCollection A Γ).IsSimpleDisjoint := by
  let e := filterOccurrenceEquiv A Γ
  have he (i : Occurrence (filterCollection A Γ)) :
      occurrenceLoop i = occurrenceLoop (e.symm i).val := by
    have hh := filterOccurrenceEquiv_loop A Γ (e.symm i)
    change occurrenceLoop (e (e.symm i)) = _ at hh
    simpa only [e.apply_symm_apply] using hh
  refine ⟨fun i => ?_, ?_⟩
  · rw [he i]
    exact hΓ.1 _
  intro i j hij
  rw [he i, he j]
  apply hΓ.2
  intro h
  exact hij (e.symm.injective (Subtype.ext h))

#print axioms filterCollection_simpleDisjoint

end CriticalFK.P38
