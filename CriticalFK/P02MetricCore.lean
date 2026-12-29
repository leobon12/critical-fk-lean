import CriticalFK.P02Definitions

/-! The local metric properties needed for transfer of conformal covariance.
Neither covariance nor Weyl scaling is assumed in this intermediate interface. -/
noncomputable section
open MeasureTheory Set Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P02

structure LocalMetricCore (ξ : Ioi (0 : ℝ)) (D : DGMetric) (M : MetricRule) : Prop where
  measurable : ∀ U, Measurable (M U)
  homogeneous : ∀ U (h : Fld U) (c : ℝ) (x y : U),
    M U (shift h c) (x, y) = ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * M U h (x, y)
  reference : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P → ∀ U : Window,
      ∀ᵐ ω ∂P, ∀ x y : U,
        M U (LQGMetric.restrictTo U (h ω)) (x, y) = (D (h ω)).internal U (x, y)
  local_length : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, IsLocalLengthMetric (M U (h ω))
  restriction : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U V : Window) (hVU : (V : Set ℂ) ⊆ U) (h : Ω → Fld U), LocallyAC U P h →
      ∀ᵐ ω ∂P, ∀ x y : V,
        internalDistance (M U (h ω)) {z | z.1 ∈ (V : Set ℂ)}
          ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = M V (restrictField V (h ω)) (x, y)

theorem LocalMetricSystem.core {ξ : Ioi (0 : ℝ)} {D : DGMetric} {M : MetricRule}
    (h : LocalMetricSystem ξ D M) : LocalMetricCore ξ D M :=
  ⟨h.measurable, h.homogeneous, h.reference, h.local_length, h.restriction⟩

end CriticalFK.P02
