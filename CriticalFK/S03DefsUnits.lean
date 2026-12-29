import CriticalFK.F03Definitions
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Section 3 units. All sequences are total; asymptotic statements start at 2. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.S03

/-- Triangle fugacity, p.27. -/
def X : ℝ := 1 / (4 * sqrt 2)
/-- Reuse the existing analytic unit: there is only one square-root-eight definition. -/
abbrev cStar : ℝ := F03.cStar
/-- Perimeter unit; in particular `B 1 = 0`, not a positive scale at size one. -/
def B (n : ℕ) : ℝ := (2 / π) * sqrt n * log n
/-- Disk volume unit, only positive for perimeter at least two. -/
def v (p : ℕ) : ℝ := log p ^ 2 / (p : ℝ) ^ 2
/-- Inverse exponential density, extended by zero on the whole negative half-line. -/
def d (s y : ℝ) : ℝ := if 0 < y then s ^ 2 / y ^ 2 * exp (-s ^ 2 / y) else 0
def inverseExponentialLaw (s : ℝ) : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (d s y))
def h (y : ℝ) : ℝ := d (π / sqrt 8) y
def exponentialLaw : Measure ℝ :=
  volume.withDensity (fun y => ENNReal.ofReal (if 0 < y then exp (-y) else 0))
/-- Weak convergence of finite Borel measures: every bounded continuous real test.
Finiteness and probability are separate obligations, not hypotheses hidden in a bundle. -/
def WeakLimit {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : ℕ → Measure α) (ν : Measure α) : Prop :=
  (∀ n, IsFiniteMeasure (μ n)) ∧ IsFiniteMeasure ν ∧
    ∀ f : BoundedContinuousFunction α ℝ, Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))

example : B 1 = 0 := by simp [B]
example : v 1 = 0 := by simp [v]
example (s : ℝ) : d s 0 = 0 := by simp [d]
example : X > 0 := by unfold X; positivity
example : cStar = sqrt 8 := rfl
example (s : ℝ) : inverseExponentialLaw s =
    volume.withDensity (fun y => ENNReal.ofReal (d s y)) := rfl
end CriticalFK.S03
