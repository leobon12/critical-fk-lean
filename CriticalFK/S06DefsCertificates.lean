import CriticalFK.S06DefsChains

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- Joint perimeter/sample measurability; one family of versions for every s>0.
The perimeter parameter is not conditioned using arbitrary null-event versions. -/
def ParentLowerVersion (γ ε : ℝ) (L : ℝ → StripNoise → ℝ≥0∞) : Prop :=
  Measurable (fun p : ℝ × StripNoise => L p.1 p.2) ∧ ∀ s > 0,
    L s =ᵐ[shapeLaw γ] (fun ω => lowerCost (points dWin) (unitProxy γ (diskField γ s ω)) ε)

/-- Borel version of the raw infimum, chosen JOINTLY in perimeter and sample.
Existence, positive lower bounds and uniform tails are separate obligations. -/
def parentLower (γ s ε : ℝ) : StripNoise → ℝ≥0∞ :=
  if h : ∃ L, ParentLowerVersion γ ε L then h.choose s else fun _ => 0

/-- Borel representative of the countable access majorant under the actual
tilted law. This does not change its law or any almost-sure all-point assertion. -/
def accessVersion (γ θ : ℝ) : StripNoise → ℝ≥0∞ :=
  if h : ∃ K : StripNoise → ℝ≥0∞, Measurable K ∧
    K =ᵐ[shapeLaw γ] accessConstant γ θ then h.choose else fun _ => 0

lemma accessVersion_of_exists (γ θ : ℝ)
    (h : ∃ K : StripNoise → ℝ≥0∞, Measurable K ∧ K =ᵐ[shapeLaw γ] accessConstant γ θ) :
    Measurable (accessVersion γ θ) ∧ accessVersion γ θ =ᵐ[shapeLaw γ] accessConstant γ θ := by
  simp only [accessVersion, dite_eq_left h]
  exact h.choose_spec
lemma parentLower_of_exists (γ ε : ℝ) (h : ∃ L, ParentLowerVersion γ ε L) :
    ParentLowerVersion γ ε (fun s => parentLower γ s ε) := by
  simp only [parentLower, dite_eq_left h]
  exact h.choose_spec

end CriticalFK.S06
