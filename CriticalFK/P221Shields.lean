import CriticalFK.S11StatementsShields

/-! The internal-hierarchy conclusion of P6.11, separately from its crossing
claim. This file does not assume P6.11-crossing. -/
noncomputable section
open Set MeasureTheory IGBlueprint
namespace CriticalFK.P221
open S11

theorem internal_or_shield_of (h : S11.L6_10) :
    ForComparisons (fun d J roots K U =>
      ∀ z ∈ K, CommonInternalAt d J roots U z ∨
        ∃ V B shields, ShieldAt d J roots U z V B shields) := by
  intro d hd K U p q hb κ hκ
  filter_upwards [h d hd K U p q hb κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr z hz
  rcases hJ roots hr z hz with hi | ⟨V, B, shields, hshield, _⟩
  · exact Or.inl hi
  · exact Or.inr ⟨V, B, shields, hshield⟩

end CriticalFK.P221
