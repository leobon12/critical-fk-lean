import CriticalFK.I01DefsRawBuffers
import CriticalFK.I01StatementsChartReadouts

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- REPLACED by RawRecordExtraction_repaired of I02 (two hypotheses of p. 146 are missing here); not to be proved.
Raw record extraction, pp.145--146. from: D8_3_prototype_realized,
D8_3_quantile,U8_5_record. All maps and placements restrict together. -/
def RawRecordExtraction : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ ε : ℝ, 0 < ε → ε < 1/4 →
    ¬ S15.PositiveLowerScale ((rawPrototype x).quantile ε) →
    ∃ r : ℕ → ℕ, StrictMono r ∧ IsRawChartExtraction (x.restrict r) ∧
      (rawPrototype (x.restrict r)).quantile ε = (rawPrototype x).quantile ε ∘ r ∧
      Tendsto ((rawPrototype (x.restrict r)).quantile ε) atTop (𝓝 0)

/-- U8.3-buffer_fixed, p.143. from: L7_4,L7_20,U8_3_buffer,
SphereAnnulusAPI. This is the actual all-curve sphere specialization of the
owner's planar schema, with the same wide/measured annuli and countable tests. -/
def U8_3_buffer_fixed : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    HasRawELLimits x unit → ∀ᵐ ω ∂x.primary.law,
    ∀ e : ℝ≥0∞, 0 < e → e < ∞ →
      (∃ᶠ j in atTop, e * ENNReal.ofReal (unit j) ≤
        S15.extremalLength S15.roundArea (rawAnnulus x j ω).through) →
      ∃ q k : ℕ, ∃ e' : ℝ≥0∞, 0 < e' ∧ e' < e ∧
        (∀ᶠ j in atTop,
          S15.MandatorySubcrossing (rawWideFamily x ω j) (rawBufferedFamily x ω j q k) ∧
          S15.MandatorySubcrossing (rawBufferedFamily x ω j q k) (rawAnnulus x j ω).through) ∧
        ∀ᶠ j in atTop, e' * ENNReal.ofReal (unit j) ≤
          (rawVariationalArray x ω).value j q k

/-- Annulus sandwich repair, pp.142--143. from: U8_3_buffer_fixed.
This explicitly replaces the former unspecified smooth comparison selection. -/
def AnnulusSandwich : Prop := U8_3_buffer_fixed

theorem AnnulusSandwich_of (h : U8_3_buffer_fixed) : AnnulusSandwich := h

end CriticalFK.I01
