import CriticalFK.P493AreaEvent
import CriticalFK.P99Weak
import QLE.ApBasic

/-! Borel finite measures and area tests with measurable parameters. -/
noncomputable section
open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P493

section Coordinates
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasOuterApproxClosed X]

def measureCoordinates (μ : FiniteMeasure X) : P99.TestIndex X → ℝ≥0∞ :=
  fun i => ∫⁻ x, P99.testFamily i x ∂(μ : Measure X)

theorem measureCoordinates_continuous : Continuous (measureCoordinates (X := X)) := by
  apply continuous_pi
  intro i
  simpa only [Function.comp_def, measureCoordinates, FiniteMeasure.testAgainstNN_coe_eq] using
    ENNReal.continuous_coe.comp (FiniteMeasure.continuous_testAgainstNN_eval (P99.testFamily i))

theorem measureCoordinates_inducing : IsInducing (measureCoordinates (X := X)) := by
  apply isInducing_iff_nhds.2
  intro μ
  apply le_antisymm (measureCoordinates_continuous.tendsto μ).le_comap
  have h : Tendsto id (comap measureCoordinates (𝓝 (measureCoordinates μ))) (𝓝 μ) := by
    apply P99.tendsto_of_testFamily
    intro i
    have hi : Continuous (fun v : P99.TestIndex X → ℝ≥0∞ => v i) := continuous_apply i
    exact (hi.tendsto _).comp tendsto_comap
  exact h

theorem finiteMeasure_secondCountable : SecondCountableTopology (FiniteMeasure X) :=
  measureCoordinates_inducing.secondCountableTopology

theorem finiteMeasure_borel : BorelSpace (FiniteMeasure X) := by
  have := finiteMeasure_secondCountable (X := X)
  exact QLE.Ap.borelSpace_finiteMeasure

end Coordinates

section Measurable
variable {Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (Closeds X)] [BorelSpace (Closeds X)]

theorem measurableSet_area_bound_of_measurable (μ ν : Ω → FiniteMeasure X)
    (hμ : Measurable μ) (hν : Measurable ν) (R : Ω → Closeds X)
    (hR : Measurable R) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet {ω | ∀ S : Set X, IsClosed S →
      (μ ω : Measure X) (S \ Metric.thickening ε (R ω : Set X)) ≤
        (ν ω : Measure X) (Metric.thickening ε S) + ENNReal.ofReal ε} := by
  have := finiteMeasure_secondCountable (X := X)
  have := finiteMeasure_borel (X := X)
  let Z := (FiniteMeasure X × FiniteMeasure X) × Closeds X
  have hm := measurableSet_area_bound
    (fun z : Z => z.1.1) (fun z : Z => z.1.2)
    continuous_fst.fst continuous_fst.snd Prod.snd continuous_snd hε
  exact ((hμ.prodMk hν).prodMk hR) hm

#print axioms measurableSet_area_bound_of_measurable
end Measurable
end CriticalFK.P493
