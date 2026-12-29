import CriticalFK.P29SphereChart
import CriticalFK.P29MetricCriterion

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace CriticalFK.P29

/-- The analytic assembly; the remaining input is the pointwise topological sign lemma. -/
theorem oriented_metric_of_jacobian_nonneg (g : ST2.Sphere ≃ₜ ST2.Sphere) (U : Window)
    (hchart : ∀ z ∈ points U, g (pt z) ≠ pole) (K : ℝ≥0)
    (h : ∀ x ∈ points U, S16.quarterEccentricity (S16.planarVersion g) x ≤ (K : ℝ≥0∞))
    (hsign : ∀ x ∈ points U, DifferentiableAt ℝ (S16.planarVersion g) x →
      0 ≤ (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det) :
    S16.W12On U (S16.planarVersion g) ∧
    LusinNOn (S16.planarVersion g) (points U) ∧
    (∀ᵐ x ∂volume.restrict (points U),
      DifferentiableAt ℝ (S16.planarVersion g) x ∧
      0 < (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det ∧
      ‖fderiv ℝ (S16.planarVersion g) x‖ ^ 2 ≤
        (4 * ((K : ℝ) + 1)) *
          (S16.differentialMatrix (fderiv ℝ (S16.planarVersion g) x)).det) ∧
    ∃ C : ℝ≥0, ∀ x ∈ points U, linearDistortion (S16.planarVersion g) x ≤ (C : ℝ≥0∞) := by
  let e := windowPlanarChart g U
  have hes : e.source = points U := windowPlanarChart_source g U hchart
  have he : (e : ℂ → ℂ) = S16.planarVersion g := rfl
  have hm := metric_criterion e K (by simpa only [hes, he] using h)
  obtain ⟨hW, hN, -, hd, hl⟩ := hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hW U (by rw [hes])
  · simpa only [hes, he] using hN
  · rw [hes] at hd
    filter_upwards [hd, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    change DifferentiableAt ℝ (S16.planarVersion g) x ∧ _ at hx
    have ha := abs_of_nonneg (hsign x hxU hx.1)
    exact ⟨hx.1, by simpa only [he, ha] using hx.2.1,
      by simpa only [he, ha] using hx.2.2⟩
  · simpa only [hes, he] using hl

end CriticalFK.P29
