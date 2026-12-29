import CriticalFK.S09DefsConditioning
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

def normalizedFinite {E : Type*} [MeasurableSpace E] (μ : Measure E) : Measure E :=
  (μ univ)⁻¹ • μ

/-- Good couplings of finite intensities: masses converge separately; nonzero
windows are normalized only for representation. One common full-measure event
contains all countably indexed tests and all deterministic all-label conclusions.
The sample-space sigma algebra is the product of the specified coordinate spaces. -/
def GoodSubsequences {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ℕ → Measure E) (ν : Measure F)
    (good : (ℕ → ℕ) → (ℕ → E) → F → Prop) : Prop :=
  Tendsto (fun n => μ n univ) atTop (𝓝 (ν univ)) ∧
  (ν univ ≠ 0 → ∀ r : ℕ → ℕ, StrictMono r →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Q : Measure ((ℕ → E) × F),
      IsProbabilityMeasure Q ∧
      (∀ j, Q.map (fun x => x.1 j) = normalizedFinite (μ (r (s j)))) ∧
      Q.map Prod.snd = normalizedFinite ν ∧
      ∀ᵐ x ∂Q, good (r ∘ s) x.1 x.2)

/-- Whole random arrays: path pieces use their owner's J1 Borel space; every
coordinate carries an isolated cemetery summand and the product sigma algebra. -/
abbrev ObservationArray (PathCode : Type*) :=
  (List ℕ × ℕ → Unit ⊕ PathCode) × (List ℕ → Unit ⊕ ℝ)

def ancestorMass (outside : ℝ) (reservoir : ℕ) (n : ℕ) : ℝ :=
  outside + (reservoir : ℝ) / (2 * n)

@[simp] theorem ancestorMass_zero (a : ℝ) (n : ℕ) : ancestorMass a 0 n = a := by
  simp [ancestorMass]

@[simp] theorem normalizedFinite_zero {E : Type*} [MeasurableSpace E] :
    normalizedFinite (0 : Measure E) = 0 := by simp [normalizedFinite]

end CriticalFK.S09
