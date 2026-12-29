import CriticalFK.F01CompactChart
import CriticalFK.F01LocalDisk
import CriticalFK.F01Normalization

/-! Uniformization of compact complex spheres and of finite equilateral
triangle quotients. No global analytic existence theorem is assumed. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph pt pole)

namespace CriticalFK.F01

namespace ComplexAtlas
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (A : ComplexAtlas X)

theorem exists_uniformization (S : X ≃ₜ Sph) :
    ∃ f : X ≃ₜ Sph, A.IsUniformization f := by
  obtain ⟨c, hc, hp, hct⟩ := A.exists_disk_chart S (S.symm pole)
  have hK : IsCompact c.sourceᶜ := c.open_source.isClosed_compl.isCompact
  obtain ⟨d, hd, hsub⟩ := A.compact_chart_neighborhood S hK (fun hn => hn hp)
  have hcover : c.source ∪ d.source = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x ∈ c.source
    · exact Or.inl hx
    · exact Or.inr (hsub hx)
  exact A.exists_uniformization_of_two_charts S c d hc hd hct hcover

end ComplexAtlas

theorem exists_uniformization {n : ℕ} (P : SidePairing n)
    (hSphere : Nonempty (P.Space ≃ₜ Sph)) :
    ∃ f : P.Space ≃ₜ Sph, P.IsUniformization f := by
  let S := Classical.choice hSphere
  obtain ⟨f, hf⟩ := (P.complexAtlas S).exists_uniformization S
  exact ⟨f, P.uniformization_of_atlas S f hf⟩

theorem exists_unique_normalized {n : ℕ} (P : SidePairing n)
    (hSphere : Nonempty (P.Space ≃ₜ Sph))
    (x₀ x₁ xInf : P.Space) (h₀₁ : x₀ ≠ x₁) (h0Inf : x₀ ≠ xInf) (h1Inf : x₁ ≠ xInf) :
    ∃! f : P.Space ≃ₜ Sph, P.IsUniformization f ∧
      f x₀ = pt 0 ∧ f x₁ = pt 1 ∧ f xInf = pole := by
  obtain ⟨f, hf⟩ := exists_uniformization P hSphere
  exact exists_unique_normalized_of_uniformization P f hf x₀ x₁ xInf h₀₁ h0Inf h1Inf

end CriticalFK.F01
