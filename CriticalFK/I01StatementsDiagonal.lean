import CriticalFK.I01DefsRawStages
import CriticalFK.I01DefsSharedInput
import Mathlib.MeasureTheory.Measure.Tight

/-! One explicit measure-theoretic diagonal and its raw-map specialization.
Recoupling is allowed; no almost-sure subsequence on the old space is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.I01

/-- Decorated diagonal, pp.124--128. from: X-Prokhorov,
X-Skorokhod, countable compactness of [0,infinity]. This general lemma stays
general. The complete finite joint law, including every observation, is kept. -/
def DecoratedDiagonal : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : ℕ → Measure E) (v : ℕ → E → ℕ → ℝ≥0∞),
    (∀ j, IsProbabilityMeasure (μ j)) →
    IsTightMeasureSet (Set.range μ) → (∀ j, Measurable (v j)) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (r : ℕ → ℕ) (Z : ℕ → Ω → E × (ℕ → ℝ≥0∞))
      (Zinf : Ω → E × (ℕ → ℝ≥0∞)),
      IsProbabilityMeasure P ∧ StrictMono r ∧ Measurable Zinf ∧
      (∀ j, Measurable (Z j) ∧
        P.map (Z j) = (μ (r j)).map (fun z => (z,v (r j) z))) ∧
      ∀ᵐ ω ∂P, Tendsto (fun j => Z j ω) atTop (𝓝 (Zinf ω))

/-- Stage j of y is stage r j of x, read with a copy of the sphere and the height; in every test of the countable family B
the copies agree from some j on with the sphere and the height of y. (One fixed sphere for all stages is too much to ask:
an extraction may hide digits of its limit in the finite maps, `P538FixedEnvironment`.) -/
def NearRawStages {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (r : ℕ → ℕ) (B : ℕ → Set (S09.SphereMarked × ℝ)) : Prop :=
  y.primary.scale = x.primary.scale ∘ r ∧ ∃ s : ℕ → Ω' → RawStage,
    (∀ j, Measurable (rawStage x (r j)) ∧ Measurable (s j) ∧
      y.primary.law.map (s j) = x.primary.law.map (rawStage x (r j))) ∧
    ∀ᵐ ω ∂y.primary.law,
      (∀ j, (s j ω).1 = y.primary.finite j ω ∧ (s j ω).2.1 = (rawStage y j ω).2.1) ∧
      ∀ c, ∀ᶠ j in atTop, ((s j ω).2.2 ∈ B c ↔ (y.sphere ω,y.height ω) ∈ B c)

/-- Raw decorated recoupling, pp.124--128,143. from: DecoratedDiagonal,
P5_16,P5_17,P5_18,FiniteFanRealization,MosaicMeasurability,
SphereAnnulusAPI. The topology is on the Section 5 surface/contour codes,
NOT on the varying finite maps themselves. Each stage keeps the law of finite map,
chart, sphere and height; the spheres of the stages agree with the limit in the end
in countably many tests chosen before. The law of the embedded input is the old one. -/
def RawDecoratedRecoupling : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ unit : ℕ → ℝ, (∀ j, 0 < unit j) →
    ∀ B : ℕ → Set (S09.SphereMarked × ℝ), (∀ c, MeasurableSet (B c)) →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      StrictMono r ∧ IsRawChartExtraction y ∧ NearRawStages x y r B ∧
      HasRawELLimits y (unit ∘ r) ∧ inputLaw y = inputLaw x

/-- Raw quantile transport, p.143. from: SphereAnnulusAPI,
D8_3_prototype_realized. Preserving the chart as well as the finite map is
essential, because the annulus is selected in comparison coordinates. -/
def RawQuantileTransport : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (r : ℕ → ℕ),
    IsRawChartExtraction x → IsRawChartExtraction y → SameRawStages x y r →
    ∀ ε : ℝ, (rawPrototype y).quantile ε = (rawPrototype x).quantile ε ∘ r

end CriticalFK.I01
