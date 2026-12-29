import CriticalFK.S10DefsSweep
import Mathlib.Analysis.Complex.Conformal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S10

def boundaryTent (width depth : ℝ) (ζ : ℂ) (t : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ dist z ζ ≤ width * t ∧ 1 - ‖z‖ ≤ depth * t}

def LongTentContact (width depth : ℝ) (ζ : ℂ) (t : ℝ) (j : ℕ)
    (c : ℝ) (h : Fld dWin) : Prop :=
  ∃ i, CellIndex dWin (halfLayer dWin c h) i ∧
    (closure (points (cell dWin (halfLayer dWin c h) i)) ∩
      boundaryTent width depth ζ t).Nonempty ∧
    (2 : ℝ) ^ j * t ≤ Metric.diam (closure (points (cell dWin (halfLayer dWin c h) i)))

def JordanConformalMap (f : ℂ → ℂ) (U : Window) : Prop :=
  IsJordanWindow U ∧ DifferentiableOn ℂ f D ∧ (∀ z ∈ D, deriv f z ≠ 0) ∧
    BijOn f D (points U) ∧
    ContinuousOn f (closure D) ∧ InjOn f (closure D)

def LargeCell (f : ℂ → ℂ) (r c : ℝ) (h : Fld dWin) : Prop :=
  ∃ i, CellIndex dWin (halfLayer dWin c h) i ∧
    r < Metric.diam (f '' closure (points (cell dWin (halfLayer dWin c h) i)))

def imageEnergy (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z in D, ENNReal.ofReal (‖deriv f z‖ ^ 2)

example (t : ℝ) (ζ : ℂ) (hz : ‖ζ‖ = 1) (ht : 0 ≤ t) :
    ζ ∈ boundaryTent 1 1 ζ t := by
  simp [boundaryTent, hz, ht]

end CriticalFK.S10
