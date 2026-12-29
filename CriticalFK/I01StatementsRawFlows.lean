import CriticalFK.I01DefsRawFlows
import CriticalFK.S15StatementsBudgets

/-! Closed flow obligations. Every curve is a path on the original finite
conformal sphere before projection and the explicit clock change. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Spherical Jordan-annulus API, p.138. from: U8_1_reciprocity,
U8_1_cylinder,U8_1_conformal. The chart at infinity is changed simultaneously
for arclength and background area. -/
def SphereAnnulusAPI : Prop :=
  (∀ a : S15.JordanRing ST1.Sphere, a.Jordan →
    0 < S15.extremalLength S15.roundArea a.through ∧
      S15.extremalLength S15.roundArea a.through < ∞) ∧
  @Measurable {a : S15.JordanRing ST1.Sphere // a.Jordan} ℝ≥0∞
    inferInstance inferInstance
    (fun a => S15.extremalLength S15.roundArea a.val.through) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∃ F, RawFlowSpec x F

/-- U8.1-cylinder actual measurable selector, p.138. from: SphereAnnulusAPI.
This discharges the fallback branch in finiteRawFlow. -/
def RawFlowRealization : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → RawFlowSpec x (finiteRawFlow x)

/-- REPLACED by U8_5_tight_repaired of I02 (two hypotheses of p. 146 are missing here); not to be proved.
U8.5-tight, p.146. from: D8_3_prototype_realized,D8_3_quantile,
RawFlowRealization,U8_3_buffer_fixed,U8_5_charge,U8_5_advance,
U8_5_clock_tight. The limsup event is retained; it is not replaced by an
eventual small-cost event. -/
def U8_5_tight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    Tendsto ((rawPrototype x).quantile ε) atTop (𝓝 0) →
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_tight (smallRawFlows x ε ω) prototypeCompact 1 ∧
      RawFlowCluster x ε ω (limitingRawFlow x ε ω) ∧
      S15.FlowIn (limitingRawFlow x ε ω) prototypeCompact 1

/-- REPLACED by U8_5_occupation_repaired of I02 (two hypotheses of p. 146 are missing here); not to be proved.
U8.5-occupation, pp.146--147. from: U8_5_tight,U8_5_charge,
U8_5_advance,U8_5_occupation_criterion. The selected weak cluster point has
square-root area control; bounded or L2 occupation density is not claimed. -/
def U8_5_occupation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    Tendsto ((rawPrototype x).quantile ε) atTop (𝓝 0) →
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_occupation (limitingRawFlow x ε ω)

theorem RawFlowRealization_of (h : SphereAnnulusAPI) : RawFlowRealization := by
  intro Ω _ x hx
  exact finiteRawFlow_spec x (h.2.2 Ω x hx)

end CriticalFK.I01
