import CriticalFK.P215Hitting
import Mathlib.Topology.Connected.Clopen

/-! Connected subsets of a graph ball have finite wall-arc connections in
any prescribed open neighborhood. This applies to active-hole boundaries. -/
noncomputable section
open Set Topology IGBlueprint
namespace CriticalFK.P215
open S10

theorem wallJoin_of_preconnected {G : WallGraph} {j : ℕ}
    (h : ShortConnections G j) {N K : Region} (hN : IsOpen N)
    (hK : IsPreconnected K) (hball : K ⊆ graphBall G j) (hKN : K ⊆ N)
    {x y : Sph} (hx : x ∈ K) (hy : y ∈ K) : WallJoin G j N x y := by
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have ho : ∀ z, IsOpen {w : K | WallJoin G j N z w} :=
    wallJoin_class_open h hN continuous_subtype_val
      (fun w => hball w.property) (fun w => hKN w.property)
  have hc : IsClosed {w : K | WallJoin G j N x w} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    refine ⟨{w : K | WallJoin G j N z w}, ?_, ho z,
      wallJoin_refl (hball z.property) (hKN z.property)⟩
    intro w hzw hxw
    exact hz (wallJoin_trans hxw (wallJoin_symm hzw))
  have he : {w : K | WallJoin G j N x w} = univ :=
    IsClopen.eq_univ ⟨hc, ho x⟩ ⟨⟨x, hx⟩, wallJoin_refl (hball hx) (hKN hx)⟩
  have hy' : (⟨y, hy⟩ : K) ∈ {w : K | WallJoin G j N x w} := he ▸ mem_univ _
  exact hy'

end CriticalFK.P215
