import CriticalFK.P07DensityMap
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace CriticalFK.P07.Gaussian

/-- Adding common independent randomness preserves the second-moment bound,
as does any subsequent measurable reconstruction. -/
theorem density_independent_reconstruction
    {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace E]
    (μ ν : Measure X) (ρ : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (q : X → ℝ≥0∞) (hq : Measurable q)
    (he : ν = μ.withDensity q) (B : ℝ≥0∞) (hB : (∫⁻ x, q x ^ 2 ∂μ) ≤ B)
    (f : X × Y → E) (hf : Measurable f) :
    ∃ Q : E → ℝ≥0∞, Measurable Q ∧
      (ν.prod ρ).map f = ((μ.prod ρ).map f).withDensity Q ∧
      (∫⁻ x, Q x ^ 2 ∂(μ.prod ρ).map f) ≤ B := by
  apply map_density_secondMoment (μ.prod ρ) (ν.prod ρ) (fun z => q z.1)
    (hq.comp measurable_fst) (by rw [he, prod_withDensity_left hq]) B _ f hf
  have hm : Measurable (fun z : X × Y => q z.1 ^ 2) := (hq.comp measurable_fst).pow_const 2
  rw [lintegral_prod _ hm.aemeasurable]
  simpa using hB

end CriticalFK.P07.Gaussian
