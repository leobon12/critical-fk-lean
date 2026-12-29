import CriticalFK.F06Geometry
import CriticalFK.F06SphereTopology

/-! # Choosing and controlling the small side of a lifted Jordan cycle -/

namespace CriticalFK.F06

open Set MoT.Top.Moore MoT.Pf.S01_M4

/-- A Jordan cycle whose image avoids the joining tube of `K` has a side containing
no lift of `K`, provided `K` has a lift. This selects the small face of each lifted grid
cycle without making an orientation choice. -/
theorem controlled_jordan_side {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hcK : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ J : Set (X n), IsSCC J →
      (∀ x ∈ J, G n x ∉ U) → (G n ⁻¹' K).Nonempty →
      ∃ W V : Set (X n), IsFace W ∧ IsFace V ∧ frontier W = J ∧ frontier V = J ∧
        Disjoint W V ∧ Jᶜ = W ∪ V ∧ G n ⁻¹' K ⊆ V ∧ W ⊆ G n ⁻¹' Kᶜ := by
  obtain ⟨N, hN⟩ := exclude_lifts_from_region G hdense hlift hK hcK hU hKU
  refine ⟨N, fun n hn J hJ hJU hne => ?_⟩
  obtain ⟨b, hb⟩ := hne
  obtain ⟨A, B, hA, hB, hAf, hBf, hd, hcov⟩ :=
    MoT.Pf.S01_M4.SphereLike.jordan (sphereLike_of_isTopSphere (hX n)) hJ
  have hbJ : b ∈ Jᶜ := fun h => hJU b h (hKU hb)
  have key : ∀ W V : Set (X n), IsFace W → IsFace V → frontier W = J → frontier V = J →
      Disjoint W V → Jᶜ = W ∪ V → b ∈ V →
      G n ⁻¹' K ⊆ V ∧ W ⊆ G n ⁻¹' Kᶜ := by
    intro W V hW _ hWf _ hdWV hWV hbV
    have hWK : W ⊆ G n ⁻¹' Kᶜ :=
      hN n hn W hW.1 (fun x hx => hJU x (hWf ▸ hx))
        ⟨b, fun hbW => disjoint_left.1 hdWV hbW hbV, hb⟩
    refine ⟨fun x hx => ?_, hWK⟩
    have hxJ : x ∈ Jᶜ := fun hxJ => hJU x hxJ (hKU hx)
    exact (hWV ▸ hxJ : x ∈ W ∪ V).resolve_left (fun hxW => hWK hxW hx)
  rcases (hcov ▸ hbJ : b ∈ A ∪ B) with hbA | hbB
  · have hcov' : Jᶜ = B ∪ A := hcov.trans (union_comm _ _)
    exact ⟨B, A, hB, hA, hBf, hAf, hd.symm, hcov',
      key B A hB hA hBf hAf hd.symm hcov' hbA⟩
  · exact ⟨A, B, hA, hB, hAf, hBf, hd, hcov,
      key A B hA hB hAf hBf hd hcov hbB⟩

/-- A face disjoint from a graph containing its frontier is a whole complementary
component of that graph. -/
theorem face_eq_graph_component {X : Type*} [TopologicalSpace X]
    {W Γ : Set X} (hW : IsFace W) (hbd : frontier W ⊆ Γ) (hd : Disjoint W Γ)
    {x : X} (hx : x ∈ W) : W = connectedComponentIn Γᶜ x := by
  have hWΓ : W ⊆ Γᶜ := fun y hy => disjoint_left.1 hd hy
  apply Subset.antisymm
  · exact hW.2.1.isPreconnected.subset_connectedComponentIn hx hWΓ
  · apply subset_of_disjoint_frontier hW.1 isPreconnected_connectedComponentIn
    · exact disjoint_left.2 fun y hy hybd => connectedComponentIn_subset Γᶜ x hy (hbd hybd)
    · exact ⟨x, mem_connectedComponentIn (hWΓ hx), hx⟩

end CriticalFK.F06
