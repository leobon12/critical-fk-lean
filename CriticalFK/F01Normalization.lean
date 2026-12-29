import CriticalFK.F01Postcompose

/-! Normalization and normalized uniqueness once a uniformization exists.
This is an assembly lemma; global existence is still a separate obligation. -/

noncomputable section
open IGBlueprint (Sph pt pole)

namespace CriticalFK.F01

theorem normalized_uniformization_unique {n : ℕ} (P : SidePairing n)
    (f g : P.Space ≃ₜ Sph) (hf : P.IsUniformization f) (hg : P.IsUniformization g)
    (x₀ x₁ xInf : P.Space)
    (hf₀ : f x₀ = pt 0) (hf₁ : f x₁ = pt 1) (hfInf : f xInf = pole)
    (hg₀ : g x₀ = pt 0) (hg₁ : g x₁ = pt 1) (hgInf : g xInf = pole) : f = g :=
  eq_of_mobius_comparison f g x₀ x₁ xInf hf₀ hf₁ hfInf hg₀ hg₁ hgInf
    (unique_up_to_mobius P f g hf hg)

theorem exists_unique_normalized_of_uniformization {n : ℕ} (P : SidePairing n)
    (f : P.Space ≃ₜ Sph) (hf : P.IsUniformization f)
    (x₀ x₁ xInf : P.Space) (h₀₁ : x₀ ≠ x₁) (h0Inf : x₀ ≠ xInf) (h1Inf : x₁ ≠ xInf) :
    ∃! g : P.Space ≃ₜ Sph, P.IsUniformization g ∧
      g x₀ = pt 0 ∧ g x₁ = pt 1 ∧ g xInf = pole := by
  obtain ⟨M, hM, hM₀, hM₁, hMInf⟩ := exists_normalizing_mobius
    (f x₀) (f x₁) (f xInf)
    (fun h => h₀₁ (f.injective h)) (fun h => h0Inf (f.injective h))
    (fun h => h1Inf (f.injective h))
  refine ⟨f.trans M, ⟨hf.postcomp M hM, hM₀, hM₁, hMInf⟩, ?_⟩
  intro g hg
  exact normalized_uniformization_unique P g (f.trans M) hg.1 (hf.postcomp M hM)
    x₀ x₁ xInf hg.2.1 hg.2.2.1 hg.2.2.2 hM₀ hM₁ hMInf

theorem normalized_existence_iff {n : ℕ} (P : SidePairing n)
    (x₀ x₁ xInf : P.Space) (h₀₁ : x₀ ≠ x₁) (h0Inf : x₀ ≠ xInf) (h1Inf : x₁ ≠ xInf) :
    (∃ f : P.Space ≃ₜ Sph, P.IsUniformization f) ↔
      ∃! f : P.Space ≃ₜ Sph, P.IsUniformization f ∧
        f x₀ = pt 0 ∧ f x₁ = pt 1 ∧ f xInf = pole := by
  constructor
  · rintro ⟨f, hf⟩
    exact exists_unique_normalized_of_uniformization P f hf x₀ x₁ xInf h₀₁ h0Inf h1Inf
  · rintro ⟨f, hf, _⟩
    exact ⟨f, hf.1⟩

end CriticalFK.F01
