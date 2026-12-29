import CriticalFK.P611Tree

/-! P611, part 9: the theorems about the constants of `S49Statements2` (after the repair of `S49.DMatch`, `S49.GoodPath`). -/

set_option autoImplicit false
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P611
open S49 (Decor)
theorem dmatch_iff {x y : Decor} {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ} : DMatch x y K K' ξ ξ' φ ↔ S49.DMatch x y K K' ξ ξ' φ :=
  ⟨fun h => ⟨h.surf, h.loops, h.clear, h.root⟩, fun h => ⟨h.surf, h.loops, h.clear, h.root⟩⟩
theorem E2_paste_of : S49.E2_paste := by
  intro x y c c' d e Δ Δ' hd he hx hy hr Sx Sy s m hm hc K K' ξ ξ' φ hξ hξ' M Cx Cy
  obtain ⟨ψ, h⟩ := E2_paste_repaired x y c c' d e Δ Δ' hd he hx hy hr Sx Sy s m hm hc K K' ξ ξ' φ hξ hξ' (dmatch_iff.2 M) Cx Cy
  exact ⟨ψ, dmatch_iff.1 h⟩
theorem E2_tree_of : S49.E2_tree := by
  intro R hR 𝒞 h𝒞 x y s σ hσ gx gy ho w w' hw hw' K K' ξ ξ' φ hst M
  obtain ⟨ψ, h⟩ := E2_tree_repaired R hR 𝒞 h𝒞 x y s σ hσ gx gy ho w w' hw hw' K K' ξ ξ' φ hst (dmatch_iff.2 M)
  exact ⟨ψ, dmatch_iff.1 h⟩
end CriticalFK.P611
