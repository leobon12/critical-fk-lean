import CriticalFK.S42Statements

/-! # P459, part 4: `SameNest` is symmetric for closed trees -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

theorem same_symm {N N' : Nest} (hN : ∀ σ k, N σ = none → N (k :: σ) = none) (hN' : ∀ σ k, N' σ = none → N' (k :: σ) = none)
    (h : SameNest N N') : SameNest N' N := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  have live : ∀ σ k, (N (k :: σ)).isSome → (N σ).isSome := fun σ k h => by
    by_contra hc
    rw [Option.not_isSome_iff_eq_none] at hc
    simp [hN σ k hc] at h
  have live' : ∀ σ k, (N' (k :: σ)).isSome → (N' σ).isSome := fun σ k h => by
    by_contra hc
    rw [Option.not_isSome_iff_eq_none] at hc
    simp [hN' σ k hc] at h
  have par : ∀ σ τ : {σ // (N' σ).isSome}, ∀ k, σ.1 = k :: τ.1 → ∃ k', (e.symm σ).1 = k' :: (e.symm τ).1 := by
    intro σ τ k hk
    have hl : (e.symm σ).1.length = σ.1.length := by
      have := h1 (e.symm σ); rw [Equiv.apply_symm_apply] at this; exact this.symm
    rcases hc : (e.symm σ).1 with _ | ⟨k', ρ⟩
    · rw [hc, hk] at hl; simp at hl
    · have hρ : (N ρ).isSome := live ρ k' (hc ▸ (e.symm σ).2)
      obtain ⟨k'', hk''⟩ := h2 (e.symm σ) ⟨ρ, hρ⟩ k' hc
      rw [Equiv.apply_symm_apply, hk] at hk''
      have : e ⟨ρ, hρ⟩ = τ := Subtype.ext (List.cons.inj hk'').2.symm
      exact ⟨k', by rw [← this, Equiv.symm_apply_apply]⟩
  refine ⟨e.symm, fun σ => ?_, par, fun σ => ?_, fun σ σ' k k' τ hσ hσ' => ?_⟩
  · have := h1 (e.symm σ); rw [Equiv.apply_symm_apply] at this; exact this.symm
  · have := h3 (e.symm σ); simp only [Equiv.apply_symm_apply] at this; exact this.symm
  · have hτ : (N' τ).isSome := live' τ k (hσ ▸ σ.2)
    obtain ⟨j, hj⟩ := par σ ⟨τ, hτ⟩ k hσ
    obtain ⟨j', hj'⟩ := par σ' ⟨τ, hτ⟩ k' hσ'
    have := h4 (e.symm σ) (e.symm σ') j j' _ hj hj'
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

end CriticalFK.P459
