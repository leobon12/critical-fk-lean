import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The joint-law step in C2.15(b). The hypotheses state the joint measurable
comparison and the joint absolute continuity explicitly. Separate fixed-map
null events alone would not imply the conclusion. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.P03

/-- Fubini and joint absolute continuity, including dependent parameter samples. -/
theorem sampled_parameter_transfer
    {T H : Type*} [MeasurableSpace T] [MeasurableSpace H]
    (ν : Measure T) (μ : Measure H) [SFinite μ]
    (law : Measure (T × H)) (hlaw : law ≪ ν.prod μ)
    (E : Set (T × H)) (hE : MeasurableSet E)
    (hfixed : ∀ t, ∀ᵐ h ∂μ, (t, h) ∈ E) :
    ∀ᵐ th ∂law, th ∈ E :=
  hlaw.ae_le ((Measure.ae_prod_mem_iff_ae_ae_mem hE).2 (Filter.Eventually.of_forall hfixed))

/-- Metric comparisons packaged as measurable continuous-function outputs give
the joint Borel event required for the parameter transfer. -/
theorem sampled_metric_comparison
    {T H X : Type*} [MeasurableSpace T] [MeasurableSpace H]
    [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X]
    (ν : Measure T) (μ : Measure H) [SFinite μ]
    (law : Measure (T × H)) (hlaw : law ≪ ν.prod μ)
    (d e : T × H → C(X, ℝ)) (hd : Measurable d) (he : Measurable e)
    (hfixed : ∀ t, ∀ᵐ h ∂μ, d (t, h) = e (t, h)) :
    ∀ᵐ th ∂law, d th = e th :=
  sampled_parameter_transfer ν μ law hlaw _ (measurableSet_eq_fun hd he) hfixed

end CriticalFK.P03
