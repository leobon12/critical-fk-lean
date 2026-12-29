import CriticalFK.F03InversePositive

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- The singular parameter inverse, with uniqueness in the specified logarithmic ball. -/
theorem singular_inverse : ∃ σ : ℂ → ℂ,
    (∀ ε : ℝ, 0 < ε → ε < π → ∃ R : ℝ, 0 < R ∧
      DifferentiableOn ℂ σ (smallSector ε R) ∧
      ∀ δ ∈ smallSector ε R, deltaOfSigma (σ δ) = δ ∧
        σ δ ∈ Metric.ball (4 * δ / Complex.log (1 / δ) ^ 2)
          (‖4 * δ / Complex.log (1 / δ) ^ 2‖ / 2) ∧
        ∀ τ ∈ Metric.ball (4 * δ / Complex.log (1 / δ) ^ 2)
          (‖4 * δ / Complex.log (1 / δ) ^ 2‖ / 2),
          deltaOfSigma τ = δ → τ = σ δ) ∧
    SectorEquivalent σ (fun δ => 4 * δ / Complex.log (1 / δ) ^ 2) ∧
    SectorEquivalent (deriv σ) (fun δ => 4 / Complex.log (1 / δ) ^ 2) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ < R →
      (σ (δ : ℂ)).im = 0 ∧ 0 < (σ (δ : ℂ)).re ∧ (σ (δ : ℂ)).re < 1) := by
  refine ⟨singularInverse, ?_, singularInverse_equivalent,
    singularInverse_deriv_equivalent, singularInverse_positive⟩
  intro ε hε hεπ
  obtain ⟨R, hR, hs⟩ := sector_eventually_radius
    ((singularInverse_eventually_spec hε hεπ).and (singularInverse_eventually_hasDerivAt hε hεπ))
  refine ⟨R, hR, fun z hz => (hs z hz).2.differentiableAt.differentiableWithinAt, ?_⟩
  intro z hz
  have h := (hs z hz).1
  exact ⟨h.map_eq, h.mem_ball, h.unique⟩

end CriticalFK.F03
