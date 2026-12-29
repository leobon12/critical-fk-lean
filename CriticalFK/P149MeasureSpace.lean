import CriticalFK.P99Weak
import QLE.ApBasic

/-! The weak topology of finite planar measures has a countable family of
continuous coordinates. This checks the sigma algebra used in the limiting
parent-law argument. -/

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal
namespace CriticalFK.P149

def measureCoordinates (ν : FiniteMeasure ℂ) : P99.TestIndex ℂ → ℝ≥0∞ :=
  fun i => ∫⁻ x, P99.testFamily i x ∂(ν : Measure ℂ)

theorem measureCoordinates_continuous : Continuous measureCoordinates := by
  apply continuous_pi
  intro i
  simpa only [Function.comp_def, measureCoordinates, FiniteMeasure.testAgainstNN_coe_eq] using
    ENNReal.continuous_coe.comp (FiniteMeasure.continuous_testAgainstNN_eval
      (P99.testFamily i))

theorem measureCoordinates_inducing : IsInducing measureCoordinates := by
  apply isInducing_iff_nhds.2
  intro ν
  apply le_antisymm (measureCoordinates_continuous.tendsto ν).le_comap
  have h : Tendsto id (comap measureCoordinates (𝓝 (measureCoordinates ν)))
      (𝓝 ν) := by
    apply P99.tendsto_of_testFamily
    intro i
    have hi : Continuous (fun v : P99.TestIndex ℂ → ℝ≥0∞ => v i) := continuous_apply i
    exact (hi.tendsto _).comp tendsto_comap
  exact h

theorem boundaryMeasure_secondCountable : SecondCountableTopology (FiniteMeasure ℂ) :=
  measureCoordinates_inducing.secondCountableTopology

theorem boundaryMeasure_pseudoMetrizable : PseudoMetrizableSpace (FiniteMeasure ℂ) :=
  measureCoordinates_inducing.pseudoMetrizableSpace

theorem boundaryMeasure_borel : BorelSpace (FiniteMeasure ℂ) := by
  have := boundaryMeasure_secondCountable
  exact QLE.Ap.borelSpace_finiteMeasure

end CriticalFK.P149
