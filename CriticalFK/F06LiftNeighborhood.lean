import CriticalFK.F06CompactNeighborhood
import CriticalFK.F06SphereTopology

/-! # A compact connected neighborhood of every lift of a compact target set -/

namespace CriticalFK.F06

open Set

/-- All lifts of a compact connected target set eventually fit inside one compact
connected neighborhood in the preimage of any prescribed open tube. -/
theorem compact_neighborhood_of_lifts {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] (hX : ∀ n, IsTopSphere (X n)) (G : ∀ n, X n → Y)
    (hG : ∀ n, Continuous (G n)) (hdense : DenseImages G) (hlift : UniformLifts G)
    {K U : Set Y} (hK : IsCompact K) (hc : IsConnected K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ N : ℕ, ∀ n ≥ N, (G n ⁻¹' K).Nonempty →
      ∃ C : Set (X n), IsCompact C ∧ IsConnected C ∧
        G n ⁻¹' K ⊆ interior C ∧ C ⊆ G n ⁻¹' U := by
  obtain ⟨N, hN⟩ := compact_connected_lifts G hdense hlift hK hc hU hKU
  refine ⟨N, fun n hn hne => ?_⟩
  have hs := sphereLike_of_isTopSphere (hX n)
  have := hs.compact
  have := hs.metrizable
  have := hs.locPath
  let := TopologicalSpace.metrizableSpaceMetric (X n)
  obtain ⟨p, hp⟩ := hne
  obtain ⟨C, hC, hcC, -, hKC, hCU⟩ := compact_connected_neighborhood
    ((hK.isClosed.preimage (hG n)).isCompact) (hU.preimage (hG n)) (hKU hp)
    (fun x hx => hN n hn p x hp hx)
  exact ⟨C, hC, hcC, hKC, hCU⟩

end CriticalFK.F06
