import CriticalFK.F06Rectangles

/-! # Compact chart closures and the exterior faces of chart rectangles -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore

theorem closure_image_of_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ψ : X → Y} (hψ : Continuous ψ)
    {U : Set X} (hU : IsCompact (closure U)) :
    closure (ψ '' U) = ψ '' closure U := by
  exact Subset.antisymm
    (closure_minimal (image_mono subset_closure) (hU.image hψ).isClosed)
    (image_closure_subset_closure_image hψ)

theorem frontier_image_of_compact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ψ : X → Y} (hψ : IsOpenEmbedding ψ)
    {U : Set X} (hU : IsOpen U) (hc : IsCompact (closure U)) :
    frontier (ψ '' U) = ψ '' frontier U := by
  rw [(hψ.isOpenMap _ hU).frontier_eq, closure_image_of_compact hψ.continuous hc,
    ← image_sdiff hψ.injective, hU.frontier_eq]

theorem exterior_face {X : Type*} [TopologicalSpace X] (h : SphereLike X)
    {W : Set X} (hW : IsFace W) :
    IsFace (closure W)ᶜ ∧ frontier (closure W)ᶜ = frontier W ∧
      closure (closure W)ᶜ = Wᶜ := by
  obtain ⟨V,hV,hVf,hd,hcov⟩ := MoT.Pf.S01_M9.face_other h hW
  have he : V = (closure W)ᶜ := by
    rw [closure_eq_self_union_frontier]
    apply Subset.antisymm
    · intro x hxV hx
      rcases hx with hx | hx
      · exact disjoint_left.1 hd hx hxV
      · have hxVf : x ∈ frontier V := hVf.symm ▸ hx
        exact hxVf.2 (by simpa only [hV.1.interior_eq] using hxV)
    · intro x hx
      have hxf : x ∉ frontier W := fun hf => hx (Or.inr hf)
      have hnot : x ∉ W := fun hw => hx (Or.inl hw)
      exact (hcov ▸ hxf : x ∈ W ∪ V).resolve_left hnot
  refine ⟨he ▸ hV,he ▸ hVf,?_⟩
  rw [closure_compl, MoT.Pf.S01_M9.face_regular h hW]

theorem closure_embedded_rect {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    closure (ψ '' openRect x₀ x₁ y₀ y₁) = ψ '' closedRect x₀ x₁ y₀ y₁ := by
  rw [closure_image_of_compact hψ.continuous
    (by rw [closure_openRect hx hy]; exact isCompact_closedRect _ _ _ _),
    closure_openRect hx hy]

theorem frontier_embedded_rect {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    frontier (ψ '' openRect x₀ x₁ y₀ y₁) = ψ '' frontier (openRect x₀ x₁ y₀ y₁) :=
  frontier_image_of_compact hψ (isOpen_openRect _ _ _ _)
    (by rw [closure_openRect hx hy]; exact isCompact_closedRect _ _ _ _)

theorem isFace_embedded_rect {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) :
    IsFace (ψ '' openRect x₀ x₁ y₀ y₁) := by
  exact isFace_embedded_convex hψ (isOpen_openRect _ _ _ _) (convex_openRect _ _ _ _)
    ((isCompact_closedRect _ _ _ _).isBounded.subset
      (fun _ h => ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩))
    (nonempty_openRect hx hy)

end CriticalFK.F06
