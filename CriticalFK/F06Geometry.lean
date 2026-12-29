import CriticalFK.F06Lifts
import MoT.Pf.S01_M4

/-! # Two geometric consequences needed by the grid argument -/

namespace CriticalFK.F06

open Set MoT.Top.Moore

/-- The joining paths can be simplified to embedded arcs without leaving the target tube.
The endpoints must be distinct, as required for an arc. -/
theorem compact_connected_arc_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    [∀ n, T2Space (X n)] {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hconn : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x y : X n, x ≠ y → G n x ∈ K → G n y ∈ K →
      ∃ A : Set (X n), IsArc A x y ∧ A ⊆ G n ⁻¹' U := by
  obtain ⟨N, hN⟩ := compact_connected_lifts G hdense hlift hK hconn hU hKU
  refine ⟨N, fun n hn x y hxy hx hy => ?_⟩
  have hj := hN n hn x y hx hy
  obtain ⟨A, hA, hsub⟩ := MoT.Pf.S01_M3.exists_arc_of_path hxy hj.somePath
  exact ⟨A, hA, hsub.trans (range_subset_iff.2 hj.somePath_mem)⟩

/-- The face-control argument on p. 78. If the boundary avoids the tube and one lift of `K`
lies outside the region, every lift of `K` lies outside the region. -/
theorem exclude_lifts_from_region {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (G : ∀ n, X n → Y)
    (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hconn : IsConnected K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ W : Set (X n), IsOpen W →
      (∀ x ∈ frontier W, G n x ∉ U) →
      (∃ b, b ∉ W ∧ G n b ∈ K) → ∀ x ∈ W, G n x ∉ K := by
  obtain ⟨N, hN⟩ := compact_connected_lifts G hdense hlift hK hconn hU hKU
  refine ⟨N, fun n hn W hW hfront hb x hx hxK => ?_⟩
  obtain ⟨b, hbW, hbK⟩ := hb
  have hj := hN n hn x b hxK hbK
  have hdis : Disjoint (range hj.somePath) (frontier W) := by
    apply disjoint_left.2
    rintro z ⟨t, rfl⟩ hz
    exact hfront _ hz (hj.somePath_mem t)
  have hinside := MoT.Pf.S01_M4.subset_of_disjoint_frontier hW
    (isPreconnected_range hj.somePath.continuous) hdis
    ⟨x, ⟨0, hj.somePath.source⟩, hx⟩
  exact hbW (hinside ⟨1, hj.somePath.target⟩)

end CriticalFK.F06
