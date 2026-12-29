import CriticalFK.I01StatementsActual8
import CriticalFK.I01StatementsRawFlows
import CriticalFK.I01StatementsChartReadouts
import CriticalFK.I01StatementsActualFamilies

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Unit one for passages, unit `b j` for extremal lengths. -/
def lengthUnits (b : ℕ → ℝ) : CostUnits := ⟨fun _ _ => 1, fun _ => b⟩

/-- Countably many experiments `n`, each with all its backward offsets `i`, over one embedded input. The unit of
experiment `n` is at most the quantile at level `ε n` at every offset, from some stage on (stage depends on `i`). The law of
the input is the shared one: the chart `sphere`, in which the quantiles are read, must be an ordinary frame (K35). -/
def IsBarrierArray {Ω : Type} [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (ε : ℕ → ℝ)
    (u : ℕ → ℕ → ℝ) : Prop :=
  (∀ n, 0 < ε n) ∧
  IsSurfaceFamily (fun e => y e.unpair.1 e.unpair.2) (fun e => lengthUnits (u e.unpair.1)) ∧
  ∀ n i, (∀ j, (y n i).primary.scale j = (y n 0).primary.scale j / 2 ^ i) ∧ HasRawELLimits (y n i) (u n) ∧
    (∀ᶠ j in atTop, u n j ≤ (rawPrototype (y n i)).quantile (ε n) j) ∧ IsSharedInput (inputLaw (y n i))

/-- U8.5-advance, p.146, actual raw maps. In units that respect all backward offsets there are densities, supported
in the chart, which charge every curve by its advance and whose energy is at most C|U| divided by the unit.
The threshold ε₁ is the same for all experiments of the array (the finite list of kernels of T7.24 is chosen for the
whole array first), then c, C, a for the experiment, then the sample, then the test U, then N, then j.
from: S15.U8_5_advance (pattern), S15.U8_5_charge, S15.P8_1, U8_3_buffer_fixed, P8_1_ordinary_actual (same proof),
FieldInputMeasurable, T7_24_family_actual (same proof), U8_2_conversion_actual, L7_20_product_actual (same proof). -/
def U8_5_advance_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (ε : ℕ → ℝ) (u : ℕ → ℕ → ℝ),
    IsBarrierArray y ε u → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ n, ε n < ε₁ → ∀ R : ℝ, 0 < R →
      ∃ c C a : ℝ, 0 < c ∧ 0 < C ∧ 0 < a ∧ ∀ᵐ ω ∂(y n 0).primary.law, ∀ U : Set ℂ, chartOrdinaryTest R U →
        S15.DensityBudgetOn (fun j => (rawChartReaders (y n 0) R).area j ω)
          (fun j => (rawChartReaders (y n 0) R).project j ω)
          (fun j => (rawChartReaders (y n 0) R).chartDomain j ω) (u n) U c C a

/-- The counterexample situation of p.145, for all levels at once: the units are the quantiles and tend to zero. -/
def IsRecordArray {Ω : Type} [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (ε : ℕ → ℝ) : Prop :=
  IsBarrierArray y ε (fun n => (rawPrototype (y n 0)).quantile (ε n)) ∧
  ∀ n, Tendsto ((rawPrototype (y n 0)).quantile (ε n)) atTop (𝓝 0)

/-- Record scales, p.145. If the quantiles of an extraction are not bounded below at the levels ε n, there are raw
extractions along new lows, one for each level with all its backward offsets, over one embedded input; their units
tend to zero and respect all backward offsets.
from: RawSurfaceExtractionExists, SurfaceFamilyExists, S15.U8_5_record, AnnulusSandwich, RawDecoratedRecoupling. -/
def RawRecordExtraction_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x → IsSharedInput (inputLaw x) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n ∧ ε n < 1/4 ∧ ¬ S15.PositiveLowerScale ((rawPrototype x).quantile (ε n))) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : ℕ → ℕ → RawSurfaceData Ω'), IsRecordArray y ε

/-- One row of a record array: an extraction along record scales. from: definition only. -/
def IsRecordExtraction {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ε : ℝ) : Prop :=
  IsRawChartExtraction x ∧ (∀ j, 0 < (rawPrototype x).quantile ε j) ∧
  Tendsto ((rawPrototype x).quantile ε) atTop (𝓝 0) ∧
  HasRawELLimits x ((rawPrototype x).quantile ε) ∧ OffsetBarrier x ε ((rawPrototype x).quantile ε)

/-- U8.5-tight, p.146, at record scales; the level is below one threshold ε₁ of the array, which comes from P8.1.
from: U8_5_advance_actual, S15.U8_5_clock_tight, D8_3_prototype_realized, RawFlowRealization, U8_3_buffer_fixed;
it replaces U8_5_tight. -/
def U8_5_tight_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (level : ℕ → ℝ), IsRecordArray y level →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1/4 ∧ ∀ n, level n < ε₁ → let x := y n 0; let ε := level n
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_tight (smallRawFlows x ε ω) prototypeCompact 1 ∧
      RawFlowCluster x ε ω (limitingRawFlow x ε ω) ∧
      S15.FlowIn (limitingRawFlow x ε ω) prototypeCompact 1

/-- U8.5-occupation, pp.146--147, at record scales. from: U8_5_tight_repaired, U8_5_advance_actual,
S15.U8_5_occupation_criterion; it replaces U8_5_occupation. -/
def U8_5_occupation_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (level : ℕ → ℝ), IsRecordArray y level →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1/4 ∧ ∀ n, level n < ε₁ → let x := y n 0; let ε := level n
    ∀ᵐ ω ∂(rawPrototype x).law.restrict (S15.smallMeasurements (rawPrototype x) ε),
      S15.U8_5_occupation (limitingRawFlow x ε ω)

/-- U8.5-tangent, p.147, at record scales. from: U8_5_occupation_repaired, U8_5_tight_repaired,
U8_3_buffer_fixed, L7_4, S15.U8_1_traffic; it replaces U8_5_tangent. -/
def U8_5_tangent_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (y : ℕ → ℕ → RawSurfaceData Ω) (level : ℕ → ℝ), IsRecordArray y level →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1/4 ∧ ∀ n, level n < ε₁ → let x := y n 0; let ε := level n
      S15.U8_5_tangent (rawPrototype x) ε prototypeCompact tangentAxis
        (rawDirectionalCost x ((rawPrototype x).quantile ε) 32)

/-- Each row of a record array is an extraction along record scales. -/
theorem IsRecordArray.row {Ω : Type} [MeasurableSpace Ω] {y : ℕ → ℕ → RawSurfaceData Ω} {ε : ℕ → ℝ}
    (h : IsRecordArray y ε) (n : ℕ) : IsRecordExtraction (y n 0) (ε n) := by
  obtain ⟨h, ht⟩ := h
  have hf : ∀ i, IsRawChartExtraction (y n i) ∧ ∀ j, 0 < (rawPrototype (y n 0)).quantile (ε n) j := fun i => by
    have h1 := h.2.1 (Nat.pair n i)
    simp only [Nat.unpair_pair] at h1
    exact ⟨h1.1, fun j => (h1.2.1 0 j).2⟩
  exact ⟨(hf 0).1, (hf 0).2, ht n, (h.2.2 n 0).2.1, fun i => ⟨Ω, inferInstance, y n i, (hf i).1, (h.2.2 n i).1,
    (h.2.2 n i).2.2.1⟩⟩

end CriticalFK.I01
