import CriticalFK.S06StatementsProxyLocal
import CriticalFK.S06StatementsCostsLocal
import CriticalFK.S06StatementsLower
import CriticalFK.S06StatementsBoundary
import CriticalFK.S06StatementsEstimates
import CriticalFK.S06StatementsImages
import CriticalFK.S06StatementsFamilies
import CriticalFK.S06StatementsAuxiliary
import CriticalFK.S06DefsTests

/-! S06 statement package, pp.47–51. Only logical glue is proved here. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- Lemma 4.9 from the positive certificate and uniform-tail steps. -/
theorem L4_9_of (hp : U4_9_positive) (hu : U4_9_uniform) : L4_9 := by
  intro lo hi hlo hhi ε hε
  obtain ⟨a, ha, hpa⟩ := hp lo hi hlo hhi ε hε
  obtain ⟨b, hb, hub⟩ := hu lo hi hlo hhi ε hε
  refine ⟨max a b, ⟨lt_of_lt_of_le ha.1 (le_max_left _ _), max_lt ha.2 hb.2⟩,
    fun γ s => parentLower γ s ε, ?_, ?_⟩
  · intro γ hγ
    have H := hpa γ ⟨lt_of_le_of_lt (le_max_left _ _) hγ.1, hγ.2⟩
    exact ⟨H.1.1, H.2⟩
  · intro η hη
    obtain ⟨ℓ, hℓ, htail⟩ := hub η hη
    exact ⟨ℓ, hℓ, fun γ hγ s hs =>
      htail γ ⟨lt_of_le_of_lt (le_max_right _ _) hγ.1, hγ.2⟩ s hs⟩

/-- Proposition 4.10: the display and the moment estimate refer to the SAME
explicit coefficient. Passing to its Borel representative only removes a null set. -/
theorem P4_10_of (he : E4_1) (hm : U4_10_moments) : P4_10 := by
  intro M hM
  obtain ⟨θ, hθ, a, ha, C, hC, hmom⟩ := hm M hM
  have hθ0 : θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  obtain ⟨b, hb, haccess⟩ := he θ hθ0
  refine ⟨θ, hθ0, max a b,
    ⟨lt_of_lt_of_le ha.1 (le_max_left _ _), max_lt ha.2 hb.2⟩,
    C, hC, fun γ => accessVersion γ θ, ?_, ?_⟩
  · intro γ hγ
    have H := hmom γ ⟨lt_of_le_of_lt (le_max_left _ _) hγ.1, hγ.2⟩
    exact ⟨H.1, H.2.2⟩
  · intro γ hγ
    have H := hmom γ ⟨lt_of_le_of_lt (le_max_left _ _) hγ.1, hγ.2⟩
    have H' := haccess γ ⟨lt_of_le_of_lt (le_max_right _ _) hγ.1, hγ.2⟩
    intro s hs hpos
    filter_upwards [H.2.1, H' s hs hpos] with ω hω hω'
    rw [hω]
    exact hω'
end CriticalFK.S06
