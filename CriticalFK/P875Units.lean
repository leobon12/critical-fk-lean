import CriticalFK.P553Plan

/-! P875: integer elimination by scheduling rank, for the repaired statement. Unlike
`F07.triangular_unit_generators` it needs no reordering of the coordinates: coordinates of
equal rank may be treated together. It gives all four families at once. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P875

/-- If every coordinate has a vector in `L` which is 1 there and 0 at all other
coordinates of at most its rank, all units lie in `L`. -/
theorem units_of_rank {d : ℕ} (L : Submodule ℤ (IntVec d)) (rank : Fin d → ℕ)
    (h : ∀ i, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → rank j ≤ rank i → v j = 0) :
    ∀ i, Pi.single i (1 : ℤ) ∈ L := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, rank i ≤ N :=
    ⟨Finset.univ.sup rank, fun i => Finset.le_sup (Finset.mem_univ i)⟩
  suffices H : ∀ n i, N - rank i = n → Pi.single i (1 : ℤ) ∈ L from fun i => H _ i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi
    obtain ⟨v, hv, hvi, hz⟩ := h i
    have hrepr : Pi.single i (1 : ℤ) =
        v - ∑ j ∈ Finset.univ.filter (fun j => rank i < rank j), v j • Pi.single j (1 : ℤ) := by
      funext k
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hk : k = i
      · subst hk; simp [hvi]
      · by_cases hr : rank i < rank k
        · simp [hk, hr]
        · simp [hk, hr, hz k hk (not_lt.mp hr)]
    rw [hrepr]
    refine L.sub_mem hv (Submodule.sum_mem _ fun j hj => L.smul_mem _ ?_)
    have hr := (Finset.mem_filter.mp hj).2
    exact ih (N - rank j) (by have := hN j; omega) j rfl

/-- The same for a rank in any linear order. -/
theorem units_of_order {d : ℕ} {α : Type*} [LinearOrder α] (rank : Fin d → α)
    (L : Submodule ℤ (IntVec d))
    (h : ∀ i, ∃ v ∈ L, v i = 1 ∧ ∀ j, j ≠ i → rank j ≤ rank i → v j = 0) :
    ∀ i, Pi.single i (1 : ℤ) ∈ L := by
  refine units_of_rank L (fun i => (Finset.univ.filter fun l => rank l < rank i).card) fun i => ?_
  obtain ⟨v, hv, h1, h0⟩ := h i
  refine ⟨v, hv, h1, fun j hj hr => h0 j hj ?_⟩
  by_contra hn
  rw [not_le] at hn
  refine absurd hr (not_le.mpr (Finset.card_lt_card ?_))
  refine (Finset.ssubset_iff_of_subset fun l hl => ?_).mpr ⟨i, by simp [hn], by simp⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2.trans hn⟩

/-- One radius for a chart: triangular vectors in the span of bounded one-block variations
give every coordinate family, hence Gap1 to Gap4 for this chart. -/
theorem family_of_rank (c : I01.FiniteChartCode) (β : ℕ → ℕ)
    (rank : Fin c.key.schema.first.length → ℕ)
    (h : ∀ i, ∃ v ∈ Submodule.span ℤ (P553.boundedPatchVectors c β),
      v i = 1 ∧ ∀ j, j ≠ i → rank j ≤ rank i → v j = 0) (family : Fin 4) :
    ∀ i, P553.coordinateFamily (c.key.schema.first[i]) = family →
      Pi.single i (1 : ℤ) ∈ Submodule.span ℤ (P553.boundedPatchVectors c β) :=
  fun i _ => units_of_rank _ rank h i

#print axioms units_of_rank
#print axioms units_of_order
#print axioms family_of_rank

end CriticalFK.P875
