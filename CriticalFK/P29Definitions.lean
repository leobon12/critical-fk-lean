import CriticalFK.S16DefsConformal
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-! The planar metric criterion used on paper page 149. The radius ratios
use the complete lattice `ℝ≥0∞`, so an unbounded limsup cannot become zero.
All analytic conclusions are separate from the topological hypotheses. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Lusin's property (N), for arbitrary null subsets of the specified domain. -/
def LusinNOn (f : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ E : Set ℂ, E ⊆ U → volume E = 0 → volume (f '' E) = 0

/-- The usual, equal-radius upper linear distortion. -/
def linearDistortion (f : ℂ → ℂ) (x : ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ => S16.outerRadius f x r / S16.innerRadius f x r)
    (𝓝[>] (0 : ℝ))

/-- Actual image curves crossing the concentric ring with radii `r` and `4*r`.
The arclength is the existing S15 arclength, retaining traversal multiplicity. -/
def imageRingCrossings (f : ℂ → ℂ) (x : ℂ) (r : ℝ) : Set (S15.Curve ℂ) :=
  S15.crossingFamily
    (f '' {z | r < dist z x ∧ dist z x < 4 * r})
    (f '' Metric.sphere x r) (f '' Metric.sphere x (4 * r))

/-- Unsigned conclusions of the metric criterion. The weak Sobolev condition
is local on the open source, and the differential is the classical Fréchet
differential. No differentiability or measure-class assertion is an input. -/
def MetricConclusion (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0) : Prop :=
  (∀ U : Window, points U ⊆ f.source → S16.W12On U f) ∧
  LusinNOn f f.source ∧ LusinNOn f.symm f.target ∧
  (∀ᵐ x ∂volume.restrict f.source,
    DifferentiableAt ℝ f x ∧
      0 < |(S16.differentialMatrix (fderiv ℝ f x)).det| ∧
      ‖fderiv ℝ f x‖ ^ 2 ≤
        (4 * ((K : ℝ) + 1)) * |(S16.differentialMatrix (fderiv ℝ f x)).det|) ∧
  ∃ C : ℝ≥0, ∀ x ∈ f.source, linearDistortion f x ≤ (C : ℝ≥0∞)

end CriticalFK.P29
