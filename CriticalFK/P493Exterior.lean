import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsSphere

/-! Exact outside data needed when a step is used as a reservoir. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

variable {Ω : Type} [MeasurableSpace Ω]

/-- Compatibility name for the outside clause now installed in `StepOpen`. -/
abbrev OpenExterior (O : OpenStep Ω) (T : TreeSpace Ω)
    (pick : S07.CornerPath → Option ℕ) (k : ℕ → ℕ) : Prop :=
  O.Exterior T pick k

/-- A map which ignores its filling cannot have an additive outside volume
when two eligible fillings have different volumes. -/
theorem no_constant_filling_volume (p : ℕ) (D C₀ C₁ : S08.Filling)
    (h₀ : C₀.1 = p) (h₁ : C₁.1 = p)
    (hv : S03.diskVolume C₀.2 ≠ S03.diskVolume C₁.2) :
    ¬ ∃ N : ℕ, ∀ C : S08.Filling, C.1 = p →
      S03.diskVolume D.2 = N + S03.diskVolume C.2 := by
  rintro ⟨N, hN⟩
  exact hv (Nat.add_left_cancel ((hN C₀ h₀).symm.trans (hN C₁ h₁)))

#print axioms no_constant_filling_volume
end CriticalFK.P493
