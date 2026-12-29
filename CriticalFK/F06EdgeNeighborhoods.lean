import CriticalFK.F06CompactNeighborhood
import CriticalFK.F06GraphTransport
import Mathlib.Analysis.Convex.PathConnected

/-! # Connected compact edge neighborhoods containing the target endpoints in their interior -/

namespace CriticalFK.F06

open Set Metric Topology MoT.Top.Moore MoT.Pf.S01_M4

theorem compact_arc_neighborhood {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [LocallyConnectedSpace Y] {A U : Set Y} {p q : Y}
    (hA : IsArc A p q) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ K : Set Y, IsCompact K ∧ IsConnected K ∧ A ⊆ interior K ∧ K ⊆ U := by
  have hAc : IsCompact A := by
    obtain ⟨γ,hγ,-,-,-,hR⟩ := hA
    exact hR ▸ isCompact_range hγ
  have hAp : IsPathConnected A := by
    obtain ⟨γ,hγ,-,-,-,hR⟩ := hA
    have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
    exact hR ▸ isPathConnected_range hγ
  obtain ⟨K,hK,hcK,-,hAK,hKU⟩ := compact_connected_neighborhood hAc hU
    (hAU (ends_mem_of_isArc hA).1)
    (fun x hx => (hAp.joinedIn p (ends_mem_of_isArc hA).1 x hx).mono hAU)
  exact ⟨K,hK,hcK,hAK,hKU⟩

end CriticalFK.F06
