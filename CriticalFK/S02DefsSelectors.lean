import CriticalFK.S02DefsAnnuli
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- Select the common essential value of a probability law if it is Dirac;
otherwise use the supplied default. No integrability or expectation is used. -/
def essentialValue {E : Type} [MeasurableSpace E] (defaultValue : E)
    (ν : ProbabilityMeasure E) : E :=
  if h : ∃ x : E, (ν : Measure E) = Measure.dirac x then h.choose else defaultValue

theorem essentialValue_spec {E : Type} [MeasurableSpace E] (defaultValue : E)
    (ν : ProbabilityMeasure E) (h : ∃ x : E, (ν : Measure E) = Measure.dirac x) :
    (ν : Measure E) = Measure.dirac (essentialValue defaultValue ν) := by
  simp only [essentialValue, dif_pos h]
  exact h.choose_spec

/-- The same deterministic constant is removed from both annulus inputs.
Existence of this scalar follows from SmoothBoundModConstants; no regularity of
u outside A+ enters the choice. -/
def annularCenter (M : ℝ) (u : ℂ → ℝ) : ℝ :=
  if h : ∃ c : ℝ, ∀ z ∈ (annulusPlus : Set ℂ), |u z - c| ≤ M + 1
  then h.choose else 0

def centeredAddition (M : ℝ) (u : ℂ → ℝ) : ℂ → ℝ := fun z => u z - annularCenter M u

theorem centeredAddition_bound {M : ℝ} {u : ℂ → ℝ}
    (h : SmoothBoundModConstants (annulusPlus : Set ℂ) M u) :
    ∀ z ∈ (annulusPlus : Set ℂ), |centeredAddition M u z| ≤ M + 1 := by
  obtain ⟨c, hc⟩ := h.2 1 zero_lt_one
  have hex : ∃ c : ℝ, ∀ z ∈ (annulusPlus : Set ℂ), |u z - c| ≤ M + 1 :=
    ⟨c, fun z hz => (hc z hz).1⟩
  simpa only [centeredAddition, annularCenter, dif_pos hex] using hex.choose_spec

end CriticalFK.S02
