import CriticalFK.P29OrientedAssembly
import CriticalFK.P29SphereIsotopy
import CriticalFK.P29TurnDifferential

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace CriticalFK.P29

/-- The sign follows from the topological orientation, at every point where a differential exists. -/
theorem jacobian_nonneg_of_positiveOrientation (g : ST2.Sphere ≃ₜ ST2.Sphere)
    (ho : S16.PositiveOrientation g) {x : ℂ} (hx : g (pt x) ≠ pole)
    (hd : DifferentiableAt ℝ (S16.planarVersion g) x) :
    0 ≤ (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det :=
  determinant_nonneg_of_localTurn (positiveOrientation_localTurn g ho hx) hd.hasFDerivAt

/-- The signed local metric criterion in the exact chart and orientation used by Proposition 8.5. -/
theorem oriented_metric_criterion (g : ST2.Sphere ≃ₜ ST2.Sphere) (U : Window)
    (ho : S16.PositiveOrientation g)
    (hchart : ∀ z ∈ points U, g (pt z) ≠ pole) (K : ℝ≥0)
    (h : ∀ x ∈ points U, S16.quarterEccentricity (S16.planarVersion g) x ≤ (K : ℝ≥0∞)) :
    S16.W12On U (S16.planarVersion g) ∧
    LusinNOn (S16.planarVersion g) (points U) ∧
    (∀ᵐ x ∂volume.restrict (points U),
      DifferentiableAt ℝ (S16.planarVersion g) x ∧
      0 < (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det ∧
      ‖fderiv ℝ (S16.planarVersion g) x‖ ^ 2 ≤
        (4 * ((K : ℝ) + 1)) *
          (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det) ∧
    ∃ C : ℝ≥0, ∀ x ∈ points U, linearDistortion (S16.planarVersion g) x ≤ (C : ℝ≥0∞) :=
  oriented_metric_of_jacobian_nonneg g U hchart K h
    (fun x hx hd => jacobian_nonneg_of_positiveOrientation g ho (hchart x hx) hd)

end CriticalFK.P29
