import CriticalFK.P02Definitions
import SupercriticalLQGUniqueness.Frozen.Exists_strongLQGMetric_lfppLimit
import SupercriticalLQGUniqueness.B2.Strong.WeakOfStrong
import SLUMetricAPI

noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

theorem exists_critical_strong (ξ : Ioi (0 : ℝ))
    (hQ : SupercriticalLQGUniqueness.IsLFPPExponent ξ 2) :
    ∃ D : DGMetric, IsCriticalDG ξ D := by
  obtain ⟨D, hD, _⟩ := SupercriticalLQGUniqueness.exists_strongLQGMetric_lfppLimit ξ 2 hQ
  exact ⟨D, hQ, hD⟩

theorem critical_isWeak (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D) :
    SupercriticalLQGUniqueness.IsWeakLQGMetric ξ 2 D :=
  SupercriticalLQGUniqueness.B2.Strong.isWeakLQGMetric_of_isStrongLQGMetric hD.2

theorem reference_length (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, (D (h ω)).IsLengthSpace :=
  hD.2.2.1 P h hh

theorem reference_all_constants (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, ∀ x y : ℂ,
      (D (LQGMetric.addConst (h ω) c)).1 (x, y) =
        ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * (D (h ω)).1 (x, y) := by
  filter_upwards [reference_length ξ D hD P h hh, hD.2.2.2.2.1 P h hh] with ω hlen hw
  intro c x y
  have he := congrFun (hw (ContinuousMap.const ℂ c)) (x, y)
  exact he.symm.trans (SupercriticalLQGUniqueness.weylScale_const _ _ _ hlen _)

theorem reference_locality (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) (U : Window) :
    ∃ F : Fld U → U × U → ℝ≥0∞, Measurable F ∧
      ∀ᵐ ω ∂P, (D (h ω)).internal U = F (LQGMetric.restrictTo U (h ω)) :=
  hD.2.2.2.1 P h hh U

/-- No independence, density, or measurability is required of the selected scalar:
it is chosen after intersecting the length and simultaneous Weyl events. -/
theorem reference_random_constant (ξ : Ioi (0 : ℝ)) (D : DGMetric) (hD : IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC) (hh : LQGMetric.IsGFFPlusCont h P) (c : Ω → ℝ) :
    ∀ᵐ ω ∂P, ∀ x y : ℂ,
      (D (LQGMetric.addConst (h ω) (c ω))).1 (x, y) =
        ENNReal.ofReal (Real.exp ((ξ : ℝ) * c ω)) * (D (h ω)).1 (x, y) := by
  filter_upwards [reference_all_constants ξ D hD P h hh] with ω hω
  exact hω (c ω)

end CriticalFK.P02
