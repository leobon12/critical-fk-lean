import CriticalFK.F06LiftNeighborhood
import CriticalFK.F06DiskSeparation

/-! # Embedded disks enclosing complete inverse images -/

namespace CriticalFK.F06

open Set Metric Topology

-- The planar imports add this instance. Disable it for this declaration so that
-- `Disjoint U V` uses exactly the order instances in the comparison statement.
attribute [-instance] CompleteLattice.toCompletePartialOrder in
/-- Two compact connected target sets with disjoint joining tubes lift to sets separated
by an embedded source disk. This includes the inner-ball/outer-ball construction at each
vertex of the grid: the entire inverse image of the inner ball is in the open source disk,
and the closed source disk misses the entire inverse image of the outer complement. -/
theorem disk_neighborhood_of_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hG : ∀ n, Continuous (G n)) (hdense : DenseImages G) (hlift : UniformLifts G)
    {K L U V : Set Y} (hK : IsCompact K) (hcK : IsConnected K)
    (hL : IsCompact L) (hcL : IsConnected L) (hU : IsOpen U) (hV : IsOpen V)
    (hKU : K ⊆ U) (hLV : L ⊆ V) (hUV : Disjoint U V) :
    ∃ N : ℕ, ∀ n ≥ N, (G n ⁻¹' K).Nonempty → (G n ⁻¹' L).Nonempty →
      ∃ ψ : ℂ → X n, IsOpenEmbedding ψ ∧ ∃ r : ℝ, 0 < r ∧
        G n ⁻¹' K ⊆ ψ '' ball 0 r ∧ ψ '' closedBall 0 r ⊆ G n ⁻¹' Lᶜ := by
  obtain ⟨N₁, hN₁⟩ := compact_neighborhood_of_lifts hX G hG hdense hlift hK hcK hU hKU
  obtain ⟨N₂, hN₂⟩ := compact_neighborhood_of_lifts hX G hG hdense hlift hL hcL hV hLV
  refine ⟨max N₁ N₂, fun n hn hKn hLn => ?_⟩
  obtain ⟨A, hA, hcA, hKA, hAU⟩ := hN₁ n (le_trans (le_max_left _ _) hn) hKn
  obtain ⟨B, hB, hcB, hLB, hBV⟩ := hN₂ n (le_trans (le_max_right _ _) hn) hLn
  have hd : Disjoint A B := disjoint_left.2 fun x hxA hxB =>
    disjoint_left.1 hUV (hAU hxA) (hBV hxB)
  obtain ⟨ψ, hψ, r, hr, hAD, hDB⟩ := sphere_disk_separation (hX n) hA hcA hB hcB hd
  refine ⟨ψ, hψ, r, hr, hKA.trans (interior_subset.trans hAD), ?_⟩
  intro x hx hxL
  exact hDB hx (interior_subset (hLB hxL))

end CriticalFK.F06
