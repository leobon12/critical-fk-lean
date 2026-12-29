import CriticalFK.S20StatementsEntropy

/-! P395: `U10_4_conflicts` (p.187) by degeneracy: among finitely many vertices with
at most one outgoing arrow each, one has at most one incoming arrow, hence at most
two neighbours. `CommonKernel_entropy` is the chain rule with a common kernel. -/

noncomputable section
open MeasureTheory Set Filter
namespace CriticalFK.P395

theorem conflicts_on {n : ℕ} (next : Fin n → Option (Fin n)) (hself : ∀ i, next i ≠ some i) :
    ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m → ∃ color : Fin n → Fin 3,
      ∀ i ∈ S, ∀ j ∈ S, next i = some j → color i ≠ color j := by
  intro m
  induction m with
  | zero =>
    intro S hS
    rw [Finset.card_eq_zero] at hS
    subst hS
    exact ⟨fun _ => 0, by simp⟩
  | succ m ih =>
    intro S hS
    -- a vertex with at most one incoming arrow
    obtain ⟨v, hvS, hv⟩ : ∃ v ∈ S, (S.filter (fun i => next i = some v)).card ≤ 1 := by
      by_contra! hcon
      have h1 : ∑ v ∈ S, (S.filter (fun i => next i = some v)).card ≤ S.card := by
        rw [← Finset.card_biUnion]
        · exact Finset.card_le_card (Finset.biUnion_subset.2 fun v _ => Finset.filter_subset _ _)
        · intro a _ b _ hab
          refine Finset.disjoint_left.2 fun i hi hj => hab ?_
          have h1 := (Finset.mem_filter.1 hi).2
          have h2 := (Finset.mem_filter.1 hj).2
          exact Option.some.inj (h1.symm.trans h2)
      have h2 : S.card * 2 ≤ ∑ v ∈ S, (S.filter (fun i => next i = some v)).card := by
        rw [← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun v hv => hcon v hv
      omega
    obtain ⟨c, hc⟩ := ih (S.erase v) (by rw [Finset.card_erase_of_mem hvS, hS]; rfl)
    obtain ⟨u, hu⟩ : ∃ u, S.filter (fun i => next i = some v) ⊆ {u} :=
      haveI : Nonempty (Fin n) := ⟨v⟩
      Finset.card_le_one_iff_subset_singleton.1 hv
    -- a colour which differs from the two neighbours
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ c u ∧ k ≠ c ((next v).getD v) := by
      generalize c u = a
      generalize c ((next v).getD v) = b
      revert a b
      decide
    refine ⟨Function.update c v k, fun i hi j hj hij => ?_⟩
    by_cases hiv : i = v
    · subst hiv
      have hji : j ≠ i := fun h => hself i (h ▸ hij)
      rw [Function.update_self, Function.update_of_ne hji]
      simpa [hij] using hk2
    · by_cases hjv : j = v
      · subst hjv
        have : i = u := by
          simpa using hu (Finset.mem_filter.2 ⟨hi, hij⟩)
        rw [Function.update_self, Function.update_of_ne hiv, this]
        exact hk1.symm
      · rw [Function.update_of_ne hiv, Function.update_of_ne hjv]
        exact hc i (Finset.mem_erase.2 ⟨hiv, hi⟩) j (Finset.mem_erase.2 ⟨hjv, hj⟩) hij

theorem U10_4_conflicts_of : CriticalFK.S20.U10_4_conflicts := by
  intro n next hself
  obtain ⟨c, hc⟩ := conflicts_on next hself _ Finset.univ rfl
  exact ⟨c, fun i j => hc i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

theorem CommonKernel_entropy_of : CriticalFK.S20.CommonKernel_entropy := by
  intro X U _ _ _ P Q _ _ K _
  exact InformationTheory.klDiv_compProd_left Q P K

end CriticalFK.P395
