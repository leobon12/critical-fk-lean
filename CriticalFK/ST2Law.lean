import CriticalFK.ST2Subcritical
import CriticalFK.ST2MetricCharts

/-! Page 4, the definitions for Theorem 1.1. The full statement is `ST4.T1_1_final`, its proof
`CriticalFK.theorem_1_1` (`Theorem11`). There are no hypotheses postulating a critical sphere or a metric realization. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

/-- The signed density in (1.5). Do not replace its prefactor by its positive part. -/
def derivativeDensity (h : PlaneField) (ε : ℝ) (z : ℂ) : ℝ :=
  (2 * Real.log (1 / ε) - LQGMetric.circleAvg h ε z) * ε ^ 2 *
    Real.exp (2 * LQGMetric.circleAvg h ε z)

def derivativeTest (H : HMinusOne) (ε : ℝ) (φ : C(ℂ, ℝ)) : ℝ :=
  ∫ z : ℂ, φ z * derivativeDensity (localField 2 H) ε z

def sphereTest (φ : C(ℂ, ℝ)) (x : Sphere) : ℝ := x.elim 0 φ

/-- Local weak convergence in probability of the signed approximants, against every
continuous compactly supported test off the marks. No subsequence is substituted for ε↓0. -/
structure DerivativeNormalization (P : Law) (A : HMinusOne → Measure Sphere) : Prop where
  measurable_approximants : ∀ φ : C(ℂ, ℝ), AvoidsMarks φ → ∀ ε : ℝ, 0 < ε →
    AEMeasurable (fun s : State => derivativeTest s.1 ε φ) (P : Measure State)
  integrable_approximants : ∀ φ : C(ℂ, ℝ), AvoidsMarks φ → ∀ ε : ℝ, 0 < ε →
    ∀ᵐ s ∂(P : Measure State), Integrable
      (fun z : ℂ => φ z * derivativeDensity (localField 2 s.1) ε z) volume
  measurable_limit : ∀ φ : C(ℂ, ℝ), AvoidsMarks φ →
    AEMeasurable (fun s : State => ∫ x, sphereTest φ x ∂A s.1) (P : Measure State)
  convergence : ∀ φ : C(ℂ, ℝ), AvoidsMarks φ →
    TendstoInMeasure (P : Measure State) (fun ε s => derivativeTest s.1 ε φ)
      (𝓝[>] (0 : ℝ)) (fun s => ∫ x, sphereTest φ x ∂A s.1)

structure AreaRealization (P : Law) (A : HMinusOne → Measure Sphere) : Prop where
  measurable_area : Measurable A
  equals_nu : ∀ᵐ s ∂(P : Measure State), A s.1 = (s.2 : Measure Sphere)
  derivative : DerivativeNormalization P A
  no_atoms : ∀ᵐ s ∂(P : Measure State), ∀ x : Sphere, A s.1 {x} = 0
  full_support : ∀ᵐ s ∂(P : Measure State), ∀ U : Set Sphere,
    IsOpen U → U.Nonempty → 0 < A s.1 U
  mass_one : ∀ᵐ s ∂(P : Measure State), A s.1 univ = 1
  coordinate_rule : ∀ (f : Sphere ≃ₜ Sphere), IsMobius f →
    ∀ᵐ s ∂(P : Measure State),
      A (recoordinate 2 s.1 f) = (A s.1).map f.symm
  resampled_coordinate_rule : ∀ᵐ sp ∂stateAndMarks P,
    A (resampledState sp.1 sp.2).1 = (A sp.1.1).map (normalizingMap sp.2).symm

structure ResamplingInvariant (P : Law) : Prop where
  kernel_measurable : Measurable (fun s : State =>
    (threeAreaMarks (s.2 : Measure Sphere)).map (fun p => (s, p)))
  joint_probability : IsProbabilityMeasure (stateAndMarks P)
  distinct : ∀ᵐ sp ∂stateAndMarks P, DistinctMarks sp.2
  normalized_marks : ∀ᵐ sp ∂stateAndMarks P, ∀ i,
    (normalizingMap sp.2).symm (sp.2 i) = standardMarks i
  measurable_resampling : AEMeasurable (fun sp => resampledState sp.1 sp.2) (stateAndMarks P)
  stationary : resampledLaw P = (P : Measure State)
  field_rule : ∀ᵐ sp ∂stateAndMarks P,
    FieldTransform 2 (normalizingMap sp.2)
      (localField 2 (resampledState sp.1 sp.2).1) (localField 2 sp.1.1)
  area_rule : ∀ᵐ sp ∂stateAndMarks P,
    ((resampledState sp.1 sp.2).2 : Measure Sphere) =
      (sp.1.2 : Measure Sphere).map (normalizingMap sp.2).symm

/-- All clauses of Theorem 1.1. Metric normalizations are universally quantified,
and their existence at charge two is a conclusion, not a hypothesis. -/
structure CriticalSphereLaw (P : Law) : Prop where
  subcritical_setup : ∀ γ : ℝ, Subcritical γ → SubcriticalSetup γ
  convergence : ConvergesInLaw subcriticalLaw P
  unique_limit : ∀ L : Law, ConvergesInLaw subcriticalLaw L → L = P
  nondegenerate : Nondegenerate P
  area : ∃ A : HMinusOne → Measure Sphere, AreaRealization P A
  resampling : ResamplingInvariant P
  critical_metric_exists : ∃ (ξ : Ioi (0 : ℝ)) (D : DGMetric), IsCriticalDG ξ D
  metric : ∀ (ξ : Ioi (0 : ℝ)) (D : DGMetric), IsCriticalDG ξ D →
    ∃ M : HMinusOne → SphereDistance, CompletedMetricRealization P D M

/-- Named limit law: the limit in law (1.4), unique if it exists. Theorem 1.1 asserts that it exists and
satisfies the full specification (`ST4.SphereSpecification`). -/
def Pcrit : Law := Classical.epsilon (fun P => ConvergesInLaw subcriticalLaw P)

def criticalArea : HMinusOne → Measure Sphere := Classical.epsilon (AreaRealization Pcrit)

def criticalMetric (D : DGMetric) : HMinusOne → SphereDistance :=
  Classical.epsilon (CompletedMetricRealization Pcrit D)

end CriticalFK.ST2
