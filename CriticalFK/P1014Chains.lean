import CriticalFK.P803

/-! Qualitative coalescence. The hypothesis excludes eventual periodicity
of the heights of an ORIGINAL branch. It does not choose a new random
walk after a stopping event and needs no independence of the two chains. -/
noncomputable section
set_option autoImplicit false
open Set
namespace CriticalFK.P1014

theorem chain_step {α β : Type*} {W Q : ℕ → Set α} {w q : ℕ → β}
    (hW : ∀ j, W (j + 1) ⊆ W j)
    (hw : ∀ j, w (j + 1) ≠ w j)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1))
    {j k : ℕ} (h : W j ⊆ Q k) : W (j + 1) ⊆ Q (k + 1) := by
  by_cases e : w j = q k
  · exact hWQ _ _ ((hW j).trans h) (e ▸ hw j)
  · exact (hW j).trans (hWQ _ _ h e)

theorem chain_steps {α β : Type*} {W Q : ℕ → Set α} {w q : ℕ → β}
    (hW : ∀ j, W (j + 1) ⊆ W j)
    (hw : ∀ j, w (j + 1) ≠ w j)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1))
    {j k : ℕ} (h : W j ⊆ Q k) (i : ℕ) : W (j + i) ⊆ Q (k + i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact chain_step hW hw hWQ ih

/-- A finite-width sandwich collapses if one original height chain has no
eventual period. The returned common member is below both starting cells. -/
theorem chain_common {α β : Type*} {W Q : ℕ → Set α} {w q : ℕ → β}
    (hW : ∀ j, W (j + 1) ⊆ W j) (hQ : ∀ j, Q (j + 1) ⊆ Q j)
    (hw : ∀ j, w (j + 1) ≠ w j) (hq : ∀ j, q (j + 1) ≠ q j)
    (hWQ : ∀ j k, W j ⊆ Q k → w j ≠ q k → W j ⊆ Q (k + 1))
    (hQW : ∀ j k, Q k ⊆ W j → q k ≠ w j → Q k ⊆ W (j + 1))
    (hN : ∀ v p : ℕ, 0 < p → ∃ i, w (v + p + i) ≠ w (v + i)) :
    ∀ g v r, W (v + g) ⊆ Q r → Q r ⊆ W v →
      ∃ j, v ≤ j ∧ ∃ k, r ≤ k ∧ W j = Q k := by
  intro g
  induction g with
  | zero =>
    intro v r h1 h2
    exact ⟨v, le_rfl, r, le_rfl, h1.antisymm h2⟩
  | succ g ih =>
    intro v r h1 h2
    obtain ⟨i, hne⟩ := hN v (g + 1) (by omega)
    have a1 := chain_steps hW hw hWQ h1 i
    have a2 := chain_steps hQ hq (fun j k => hQW k j) h2 i
    by_cases e : w (v + (g + 1) + i) = q (r + i)
    · have a3 := hQW _ _ a2 (by rw [← e]; exact hne)
      obtain ⟨j, hj, k, hk, he⟩ := ih (v + i + 1) (r + i)
        (by rwa [show v + i + 1 + g = v + (g + 1) + i by omega]) a3
      exact ⟨j, by omega, k, by omega, he⟩
    · have a3 := hWQ _ _ a1 e
      obtain ⟨j, hj, k, hk, he⟩ := ih (v + i + 1) (r + i + 1)
        (by rwa [show v + i + 1 + g = v + (g + 1) + i by omega])
        (chain_step hQ hq (fun j k => hQW k j) a2)
      exact ⟨j, by omega, k, by omega, he⟩

end CriticalFK.P1014
